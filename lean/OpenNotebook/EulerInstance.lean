import OpenNotebook.SeparationFamily

set_option autoImplicit false
set_option warningAsError true

/-!
# The Euler circuit behind the separation family (Note 07)

The Note 07 section *A logarithmic separation on a single cycle* replaces each edge of the complete
binary tree `B_h` by `2q` parallel edges and takes an Euler circuit. `euler q w k` lists the
departures of such a circuit of the subtree of height `k` at the vertex `w`, starting and ending
at `w`; `walk` appends the return to `w`. From each vertex the circuit visits its first child and
returns `q` times, then its second child.

* `walk_cut`: every cut of the steps of the circuit is `2q` times the cut of the tree edges, so the
  circuit uses every edge `2q` times, as far as any cut can see.
* `mem_euler`: for `h ≥ 1` every vertex of `B_h` is left at least once, so every run of the
  instance is nonempty.
-/

namespace OpenNotebook
namespace EulerInstance

open RunTrees

/-- The departures of `n` further round trips `w → c → w`. -/
def trips (n : Nat) (w c : List Bool) : List (List Bool) := (List.replicate n [w, c]).flatten

/-- The departures of the Euler circuit of the subtree of height `k` at `w`, every edge repeated
`2q` times, starting at `w`. -/
def euler (q : Nat) (w : List Bool) : Nat → List (List Bool)
  | 0 => []
  | k + 1 =>
    w :: (euler q (w ++ [false]) k ++ [w ++ [false]] ++ trips (q - 1) w (w ++ [false])) ++
      w :: (euler q (w ++ [true]) k ++ [w ++ [true]] ++ trips (q - 1) w (w ++ [true]))

/-- The closed walk: the departures followed by the return to the start. -/
def walk (q : Nat) (w : List Bool) (k : Nat) : List (List Bool) := euler q w k ++ [w]

theorem walk_succ (q : Nat) (w : List Bool) (k : Nat) :
    walk q w (k + 1) =
      w :: (walk q (w ++ [false]) k ++ trips (q - 1) w (w ++ [false]) ++
        w :: (walk q (w ++ [true]) k ++ trips (q - 1) w (w ++ [true]) ++ [w])) := by
  simp [walk, euler, List.append_assoc]

theorem walk_cons (q : Nat) (w : List Bool) (k : Nat) : ∃ t, walk q w k = w :: t := by
  cases k with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨_, walk_succ q w k⟩

theorem walk_getLast (q : Nat) (w : List Bool) (k : Nat) : (walk q w k).getLast? = some w := by
  simp [walk]

theorem pathEdges_append {V : Type} (A M : List V) (a : V) (hA : A.getLast? = some a) :
    pathEdges (A ++ M) = pathEdges A ++ pathEdges (a :: M) := by
  induction A with
  | nil => exact absurd hA (by simp)
  | cons x A ih =>
    cases A with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hA
      subst hA
      rfl
    | cons y A =>
      have hA' : (y :: A).getLast? = some a := by
        rw [List.getLast?_cons_cons] at hA
        exact hA
      show (x, y) :: pathEdges ((y :: A) ++ M) = (x, y) :: pathEdges (y :: A) ++ pathEdges (a :: M)
      rw [ih hA']
      rfl

theorem cut_cons {V : Type} [DecidableEq V] (e : V × V) (E : List (V × V)) (S : List V) :
    cut (e :: E) S = cut [e] S + cut E S := by
  unfold cut
  rw [List.countP_cons, List.countP_cons, List.countP_nil]
  omega

theorem cut_swap {V : Type} [DecidableEq V] (a b : V) (S : List V) : cut [(b, a)] S = cut [(a, b)] S := by
  unfold cut Crosses
  simp only [List.countP_cons, List.countP_nil]
  cases decide (a ∈ S) <;> cases decide (b ∈ S) <;> rfl

/-- The round trips from `c` back to `w` and on: each contributes the edge twice. -/
theorem cut_trips (n : Nat) (w c : List Bool) (M : List (List Bool)) (S : List (List Bool)) :
    cut (pathEdges (c :: (trips n w c ++ w :: M))) S =
      2 * n * cut [(w, c)] S + cut [(w, c)] S + cut (pathEdges (w :: M)) S := by
  induction n with
  | zero =>
    show cut ((c, w) :: pathEdges (w :: M)) S = _
    rw [cut_cons, cut_swap]
    omega
  | succ n ih =>
    have e : c :: (trips (n + 1) w c ++ w :: M) = c :: w :: c :: (trips n w c ++ w :: M) := by
      simp [trips, List.replicate_succ]
    rw [e]
    show cut ((c, w) :: (w, c) :: pathEdges (c :: (trips n w c ++ w :: M))) S = _
    rw [cut_cons (c, w) _ S, cut_cons (w, c) _ S, ih, cut_swap]
    simp only [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    omega

theorem pathEdges_walk (q : Nat) (w : List Bool) (k : Nat) (x : List Bool) (R : List (List Bool)) :
    pathEdges (x :: (walk q w k ++ R)) = (x, w) :: (pathEdges (walk q w k) ++ pathEdges (w :: R)) := by
  obtain ⟨t, h⟩ := walk_cons q w k
  have := pathEdges_append (walk q w k) R w (walk_getLast q w k)
  rw [h] at this ⊢
  show (x, w) :: pathEdges ((w :: t) ++ R) = _
  rw [this]

/-- **The circuit uses every edge `2q` times.** Every cut of its steps is `2q` times the cut of
the tree edges. -/
theorem walk_cut (q : Nat) (hq : 1 ≤ q) (k : Nat) :
    ∀ (w : List Bool) (S : List (List Bool)),
      cut (pathEdges (walk q w k)) S = 2 * q * cut (subEdges w k) S := by
  induction k with
  | zero =>
    intro w S
    rfl
  | succ k ih =>
    intro w S
    rw [walk_succ]
    simp only [List.append_assoc]
    rw [pathEdges_walk q (w ++ [false]) k w _, cut_cons (w, w ++ [false]) _ S, cut_append, cut_trips,
      pathEdges_walk q (w ++ [true]) k w _, cut_cons (w, w ++ [true]) _ S, cut_append]
    have e3 : (w ++ [true]) :: (trips (q - 1) w (w ++ [true]) ++ [w]) =
        (w ++ [true]) :: (trips (q - 1) w (w ++ [true]) ++ w :: []) := rfl
    rw [e3, cut_trips, ih, ih]
    show _ = 2 * q * cut ((w, w ++ [false]) :: (w, w ++ [true]) ::
      (subEdges (w ++ [false]) k ++ subEdges (w ++ [true]) k)) S
    rw [cut_cons (w, w ++ [false])
        ((w, w ++ [true]) :: (subEdges (w ++ [false]) k ++ subEdges (w ++ [true]) k)) S,
      cut_cons (w, w ++ [true]) (subEdges (w ++ [false]) k ++ subEdges (w ++ [true]) k) S, cut_append]
    have hp : cut (pathEdges [w]) S = 0 := rfl
    rw [hp]
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one]
    omega

theorem mem_walk (q : Nat) (k : Nat) :
    ∀ (w v : List Bool), v ∈ subVerts w k → v ∈ walk q w k := by
  induction k with
  | zero =>
    intro w v hv
    simpa [subVerts, walk, euler] using hv
  | succ k ih =>
    intro w v hv
    rw [walk_succ]
    simp only [subVerts, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (ih _ _ hv)))
    · apply List.mem_cons_of_mem
      apply List.mem_append_right
      apply List.mem_cons_of_mem
      exact List.mem_append_left _ (List.mem_append_left _ (ih _ _ hv))

/-- For `h ≥ 1` every vertex is left at least once by the circuit. -/
theorem mem_euler (q : Nat) (h : Nat) (hh : 1 ≤ h) (w v : List Bool) (hv : v ∈ subVerts w h) :
    v ∈ euler q w h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have hw := mem_walk q (k + 1) w v hv
  unfold walk at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hw
  · rw [List.mem_singleton.mp hw]
    simp [euler]

end EulerInstance
end OpenNotebook
