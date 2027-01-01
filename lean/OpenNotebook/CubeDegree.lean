import OpenNotebook.IsolatedModel

set_option autoImplicit false
set_option warningAsError true

/-!
# Degree on the Boolean cube

A function on the cube has degree at most `d` when it is a sum of functions each reading
at most `d` coordinates. This is the multilinear degree used in Note 05, stated without
polynomials: a mixed difference over more than `d` distinct coordinates vanishes, while a
function supported at the all-true point has a nonzero full mixed difference.
-/

namespace OpenNotebook

section Cube

variable {ι : Type} [DecidableEq ι]

/-- Points of the Boolean cube on the coordinates `ι`. -/
abbrev CubePoint (ι : Type) := ι → Bool

/-- The all-true point, where every indicator takes its designated value. -/
def cubeTop : CubePoint ι := fun _ => true

/-- The mixed difference of `f` over the listed coordinates at `x`. -/
def mixedDiff (f : CubePoint ι → Int) : List ι → CubePoint ι → Int
  | [], x => f x
  | i :: S, x =>
      mixedDiff f S (setChoice (D := fun _ => Bool) x i true) -
        mixedDiff f S (setChoice (D := fun _ => Bool) x i false)

/-- Cube points that are true outside `S`. -/
def TopOutside (S : List ι) (x : CubePoint ι) : Prop :=
  ∀ j, j ∉ S → x j = true

/-- Cube points agreeing with `z` outside `S`. -/
def AgreesOutside (S : List ι) (z x : CubePoint ι) : Prop :=
  ∀ j, j ∉ S → x j = z j

local notation "setB" => setChoice (D := fun _ => Bool)

theorem mixedDiff_add (f g : CubePoint ι → Int) (S : List ι) (x : CubePoint ι) :
    mixedDiff (fun y => f y + g y) S x = mixedDiff f S x + mixedDiff g S x := by
  induction S generalizing x with
  | nil => rfl
  | cons i S ih =>
    simp only [mixedDiff, ih]
    omega

theorem mixedDiff_zero (S : List ι) (x : CubePoint ι) :
    mixedDiff (fun _ => (0 : Int)) S x = 0 := by
  induction S generalizing x with
  | nil => rfl
  | cons i S ih => simp only [mixedDiff, ih]; omega

/-- If `g` ignores coordinate `i`, so does each of its mixed differences. -/
theorem mixedDiff_setChoice_of_invariant (g : CubePoint ι → Int) (i : ι)
    (hg : ∀ y b, g (setB y i b) = g y) :
    ∀ (S : List ι) (y : CubePoint ι) (b : Bool), mixedDiff g S (setB y i b) = mixedDiff g S y := by
  intro S
  induction S with
  | nil => intro y b; exact hg y b
  | cons j S ih =>
    intro y b
    simp only [mixedDiff]
    by_cases hji : j = i
    · subst hji
      rw [setChoice_setChoice_same, setChoice_setChoice_same]
    · rw [setChoice_comm (D := fun _ => Bool) y b true (Ne.symm hji),
        setChoice_comm (D := fun _ => Bool) y b false (Ne.symm hji), ih, ih]

/-- A function of the coordinates in `W` has zero mixed difference over any list containing a
coordinate outside `W`. -/
theorem mixedDiff_eq_zero_of_dependsOn (g : CubePoint ι → Int) (W : List ι)
    (hg : DependsOn (D := fun _ => Bool) W g) (i : ι) (hiW : i ∉ W) :
    ∀ (S : List ι), i ∈ S → ∀ x, mixedDiff g S x = 0 := by
  intro S
  induction S with
  | nil => intro h; cases h
  | cons j S ih =>
    intro hi x
    simp only [mixedDiff]
    by_cases hji : j = i
    · subst hji
      have inv : ∀ y b, g (setB y j b) = g y := fun y b => hg.setChoice_eq y hiW b
      rw [mixedDiff_setChoice_of_invariant g j inv, mixedDiff_setChoice_of_invariant g j inv]
      omega
    · have hiS : i ∈ S := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hji
        · exact h
      rw [ih hiS, ih hiS]
      omega

/-- Functions that are sums of functions reading at most `d` coordinates each. -/
inductive LowDegree (d : Nat) : (CubePoint ι → Int) → Prop
  | zero : LowDegree d (fun _ => 0)
  | addJunta {f g : CubePoint ι → Int} (W : List ι) (hW : W.length ≤ d)
      (hg : DependsOn (D := fun _ => Bool) W g) (hf : LowDegree d f) :
      LowDegree d (fun x => f x + g x)

omit [DecidableEq ι] in
theorem LowDegree.junta {d : Nat} {g : CubePoint ι → Int} (W : List ι) (hW : W.length ≤ d)
    (hg : DependsOn (D := fun _ => Bool) W g) : LowDegree d g := by
  have := LowDegree.addJunta W hW hg (LowDegree.zero (d := d))
  have e : (fun x => (0 : Int) + g x) = g := funext fun x => Int.zero_add (g x)
  rw [e] at this
  exact this

omit [DecidableEq ι] in
theorem LowDegree.const {d : Nat} (c : Int) : LowDegree (ι := ι) d (fun _ => c) :=
  LowDegree.junta [] (Nat.zero_le _) (fun _ _ _ => rfl)

omit [DecidableEq ι] in
theorem LowDegree.add {d : Nat} {f g : CubePoint ι → Int} (hf : LowDegree d f)
    (hg : LowDegree d g) : LowDegree d (fun x => f x + g x) := by
  induction hg with
  | zero =>
    have e : (fun x => f x + 0) = f := funext fun x => Int.add_zero (f x)
    rw [e]; exact hf
  | @addJunta g' h W hW hh _ ih =>
    have e : (fun x => f x + (g' x + h x)) = (fun x => (f x + g' x) + h x) :=
      funext fun x => (Int.add_assoc _ _ _).symm
    rw [e]
    exact LowDegree.addJunta W hW hh ih

omit [DecidableEq ι] in
theorem LowDegree.neg {d : Nat} {f : CubePoint ι → Int} (hf : LowDegree d f) :
    LowDegree d (fun x => -f x) := by
  induction hf with
  | zero =>
    have e : (fun _ : CubePoint ι => -(0 : Int)) = (fun _ => 0) := funext fun _ => rfl
    rw [e]; exact LowDegree.zero
  | @addJunta f' g W hW hg _ ih =>
    have e : (fun x => -(f' x + g x)) = (fun x => -f' x + -g x) :=
      funext fun x => Int.neg_add
    rw [e]
    exact LowDegree.addJunta W hW (fun α β h => by rw [hg α β h]) ih

omit [DecidableEq ι] in
theorem LowDegree.sub {d : Nat} {f g : CubePoint ι → Int} (hf : LowDegree d f)
    (hg : LowDegree d g) : LowDegree d (fun x => f x - g x) := by
  have := hf.add hg.neg
  have e : (fun x => f x + -g x) = (fun x => f x - g x) :=
    funext fun x => (Int.sub_eq_add_neg).symm
  rw [e] at this
  exact this

omit [DecidableEq ι] in
theorem LowDegree.mono {d e : Nat} (hde : d ≤ e) {f : CubePoint ι → Int} (hf : LowDegree d f) :
    LowDegree e f := by
  induction hf with
  | zero => exact LowDegree.zero
  | addJunta W hW hg _ ih => exact LowDegree.addJunta W (Nat.le_trans hW hde) hg ih

omit [DecidableEq ι] in
theorem LowDegree.mul_junta {d e : Nat} {f : CubePoint ι → Int} (hf : LowDegree d f)
    {g : CubePoint ι → Int} (W : List ι) (hW : W.length ≤ e)
    (hg : DependsOn (D := fun _ => Bool) W g) : LowDegree (d + e) (fun x => f x * g x) := by
  induction hf with
  | zero =>
    have e' : (fun x : CubePoint ι => (0 : Int) * g x) = (fun _ => 0) :=
      funext fun x => Int.zero_mul (g x)
    rw [e']; exact LowDegree.zero
  | @addJunta f' h V hV hh _ ih =>
    have e' : (fun x => (f' x + h x) * g x) = (fun x => f' x * g x + h x * g x) :=
      funext fun x => Int.add_mul _ _ _
    rw [e']
    refine LowDegree.addJunta (V ++ W) (by rw [List.length_append]; omega) ?_ ih
    intro α β hαβ
    show h α * g α = h β * g β
    have h1 : h α = h β := hh α β (fun i hi => hαβ i (List.mem_append_left _ hi))
    have h2 : g α = g β := hg α β (fun i hi => hαβ i (List.mem_append_right _ hi))
    rw [h1, h2]

omit [DecidableEq ι] in
theorem LowDegree.mul {d e : Nat} {f g : CubePoint ι → Int} (hf : LowDegree d f)
    (hg : LowDegree e g) : LowDegree (d + e) (fun x => f x * g x) := by
  induction hg with
  | zero =>
    have e' : (fun x : CubePoint ι => f x * 0) = (fun _ => 0) :=
      funext fun x => Int.mul_zero (f x)
    rw [e']; exact LowDegree.zero
  | @addJunta g' h W hW hh _ ih =>
    have e' : (fun x => f x * (g' x + h x)) = (fun x => f x * g' x + f x * h x) :=
      funext fun x => Int.mul_add _ _ _
    rw [e']
    exact ih.add (hf.mul_junta W hW hh)

/-- A sum of functions reading at most `d` coordinates has zero mixed difference over any
`d + 1` distinct coordinates. -/
theorem LowDegree.mixedDiff_eq_zero {d : Nat} {f : CubePoint ι → Int} (hf : LowDegree d f)
    (S : List ι) (hS : S.Nodup) (hlen : d < S.length) (x : CubePoint ι) :
    mixedDiff f S x = 0 := by
  induction hf generalizing x with
  | zero => exact mixedDiff_zero S x
  | @addJunta f' g W hW hg _ ih =>
    rw [mixedDiff_add, ih]
    have : ∃ i, i ∈ S ∧ i ∉ W := by
      apply Classical.byContradiction
      intro hno
      have hsub : S ⊆ W := by
        intro i hi
        apply Classical.byContradiction
        intro hiW
        exact hno ⟨i, hi, hiW⟩
      have := List.Nodup.length_le_of_subset hS hsub
      omega
    obtain ⟨i, hiS, hiW⟩ := this
    rw [mixedDiff_eq_zero_of_dependsOn g W hg i hiW S hiS x]
    omega

/-- The mixed difference only reads points agreeing with the base point outside `S`. -/
theorem mixedDiff_eq_zero_of_vanishing (f : CubePoint ι → Int) :
    ∀ (S : List ι) (z : CubePoint ι), (∀ y, AgreesOutside S z y → f y = 0) →
      mixedDiff f S z = 0 := by
  intro S
  induction S with
  | nil =>
    intro z h
    exact h z (fun _ _ => rfl)
  | cons j S ih =>
    intro z h
    simp only [mixedDiff]
    have step : ∀ c : Bool, mixedDiff f S (setB z j c) = 0 := by
      intro c
      apply ih
      intro y hy
      apply h
      intro k hk
      have hkS : k ∉ S := fun m => hk (List.mem_cons_of_mem _ m)
      have hkj : k ≠ j := fun e => hk (e ▸ List.mem_cons_self)
      rw [hy k hkS, setChoice_ne _ _ hkj]
    rw [step true, step false]
    omega

theorem mixedDiff_even_of_even (f : CubePoint ι → Int) :
    ∀ (S : List ι) (z : CubePoint ι), (∀ y, AgreesOutside S z y → f y % 2 = 0) →
      mixedDiff f S z % 2 = 0 := by
  intro S
  induction S with
  | nil =>
    intro z h
    exact h z (fun _ _ => rfl)
  | cons j S ih =>
    intro z h
    simp only [mixedDiff]
    have step : ∀ c : Bool, mixedDiff f S (setB z j c) % 2 = 0 := by
      intro c
      apply ih
      intro y hy
      apply h
      intro k hk
      have hkS : k ∉ S := fun m => hk (List.mem_cons_of_mem _ m)
      have hkj : k ≠ j := fun e => hk (e ▸ List.mem_cons_self)
      rw [hy k hkS, setChoice_ne _ _ hkj]
    have h1 := step true
    have h2 := step false
    omega

omit [DecidableEq ι] in
theorem topOutside_nil_eq {x : CubePoint ι} (h : TopOutside [] x) : x = cubeTop := by
  funext j
  exact h j (fun m => nomatch m)

/-- A function vanishing on the subcube `TopOutside S` away from the top point has full mixed
difference equal to its top value. -/
theorem mixedDiff_eq_top (f : CubePoint ι → Int) :
    ∀ (S : List ι), S.Nodup → (∀ y, TopOutside S y → y ≠ cubeTop → f y = 0) →
      ∀ x, TopOutside S x → mixedDiff f S x = f cubeTop := by
  intro S
  induction S with
  | nil =>
    intro _ _ x hx
    simp only [mixedDiff]
    rw [topOutside_nil_eq hx]
  | cons j S ih =>
    intro hnd hvan x hx
    have hjS : j ∉ S := (List.nodup_cons.mp hnd).1
    have hnd' : S.Nodup := (List.nodup_cons.mp hnd).2
    simp only [mixedDiff]
    have first : mixedDiff f S (setB x j true) = f cubeTop := by
      apply ih hnd'
      · intro y hy hne
        apply hvan y _ hne
        intro k hk
        exact hy k (fun m => hk (List.mem_cons_of_mem _ m))
      · intro k hk
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [setChoice_ne _ _ hkj]
          apply hx
          intro m
          rcases List.mem_cons.mp m with e | m
          · exact hkj e
          · exact hk m
    have second : mixedDiff f S (setB x j false) = 0 := by
      apply mixedDiff_eq_zero_of_vanishing
      intro y hy
      have hyj : y j = false := by rw [hy j hjS]; simp
      apply hvan
      · intro k hk
        have hkS : k ∉ S := fun m => hk (List.mem_cons_of_mem _ m)
        have hkj : k ≠ j := fun e => hk (e ▸ List.mem_cons_self)
        rw [hy k hkS, setChoice_ne _ _ hkj]
        exact hx k hk
      · intro e
        rw [e] at hyj
        exact Bool.noConfusion hyj
    rw [first, second]
    omega

theorem mixedDiff_even_top (f : CubePoint ι → Int) :
    ∀ (S : List ι), S.Nodup → (∀ y, TopOutside S y → y ≠ cubeTop → f y % 2 = 0) →
      ∀ x, TopOutside S x → (mixedDiff f S x - f cubeTop) % 2 = 0 := by
  intro S
  induction S with
  | nil =>
    intro _ _ x hx
    simp only [mixedDiff]
    rw [topOutside_nil_eq hx]
    omega
  | cons j S ih =>
    intro hnd hvan x hx
    have hjS : j ∉ S := (List.nodup_cons.mp hnd).1
    have hnd' : S.Nodup := (List.nodup_cons.mp hnd).2
    simp only [mixedDiff]
    have first : (mixedDiff f S (setB x j true) - f cubeTop) % 2 = 0 := by
      apply ih hnd'
      · intro y hy hne
        apply hvan y _ hne
        intro k hk
        exact hy k (fun m => hk (List.mem_cons_of_mem _ m))
      · intro k hk
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [setChoice_ne _ _ hkj]
          apply hx
          intro m
          rcases List.mem_cons.mp m with e | m
          · exact hkj e
          · exact hk m
    have second : mixedDiff f S (setB x j false) % 2 = 0 := by
      apply mixedDiff_even_of_even
      intro y hy
      have hyj : y j = false := by rw [hy j hjS]; simp
      apply hvan
      · intro k hk
        have hkS : k ∉ S := fun m => hk (List.mem_cons_of_mem _ m)
        have hkj : k ≠ j := fun e => hk (e ▸ List.mem_cons_self)
        rw [hy k hkS, setChoice_ne _ _ hkj]
        exact hx k hk
      · intro e
        rw [e] at hyj
        exact Bool.noConfusion hyj
    omega

omit [DecidableEq ι] in
theorem topOutside_top (S : List ι) : TopOutside S (cubeTop (ι := ι)) := fun _ _ => rfl

/-- The degree bound: a function of degree at most `d` that vanishes on the subcube
`TopOutside S` except at the top point, with `S` listing more than `d` distinct
coordinates, vanishes at the top point too. -/
theorem LowDegree.top_eq_zero {d : Nat} {f : CubePoint ι → Int} (hf : LowDegree d f)
    (S : List ι) (hS : S.Nodup) (hlen : d < S.length)
    (hvan : ∀ y, TopOutside S y → y ≠ cubeTop → f y = 0) : f cubeTop = 0 := by
  rw [← mixedDiff_eq_top f S hS hvan cubeTop (topOutside_top S)]
  exact hf.mixedDiff_eq_zero S hS hlen cubeTop

/-- The parity form of the same bound. -/
theorem LowDegree.top_even {d : Nat} {f : CubePoint ι → Int} (hf : LowDegree d f)
    (S : List ι) (hS : S.Nodup) (hlen : d < S.length)
    (hvan : ∀ y, TopOutside S y → y ≠ cubeTop → f y % 2 = 0) : f cubeTop % 2 = 0 := by
  have h := mixedDiff_even_top f S hS hvan cubeTop (topOutside_top S)
  rw [hf.mixedDiff_eq_zero S hS hlen cubeTop] at h
  omega

end Cube

end OpenNotebook
