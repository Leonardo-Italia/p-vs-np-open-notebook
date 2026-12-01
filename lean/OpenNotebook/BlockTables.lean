import Lean

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

/-- Keep or skip each item occurrence in its original order. -/
inductive BlockSelection {α : Type} : List α → List α → Prop
  | nil : BlockSelection [] []
  | skip (w : α) {rest chosen : List α} (h : BlockSelection rest chosen) :
      BlockSelection (w :: rest) chosen
  | take (w : α) {rest chosen : List α} (h : BlockSelection rest chosen) :
      BlockSelection (w :: rest) (w :: chosen)

def allBlockSelections {α : Type} : List α → List (List α)
  | [] => [[]]
  | w :: rest =>
    let rows := allBlockSelections rest
    rows ++ rows.map (fun row => w :: row)

theorem mem_allBlockSelections {α : Type} (weights chosen : List α) :
    chosen ∈ allBlockSelections weights ↔ BlockSelection weights chosen := by
  induction weights generalizing chosen with
  | nil =>
    constructor
    · intro h
      have eq : chosen = [] := by simpa [allBlockSelections] using h
      subst chosen
      exact BlockSelection.nil
    · intro h
      cases h
      simp [allBlockSelections]
  | cons w rest ih =>
    simp only [allBlockSelections, List.mem_append, List.mem_map]
    constructor
    · rintro (skipped | ⟨tail, kept, eq⟩)
      · exact BlockSelection.skip w ((ih chosen).mp skipped)
      · rw [← eq]
        exact BlockSelection.take w ((ih tail).mp kept)
    · intro h
      cases h with
      | skip _ tail => exact Or.inl ((ih _).mpr tail)
      | take _ tail => exact Or.inr ⟨_, (ih _).mpr tail, rfl⟩

def blockSolutions (weights : List Nat) (target length incoming outgoing : Nat) : List (List Nat) :=
  (allBlockSelections weights).filter
    (fun row => decide (row.sum + incoming = target + (2 ^ length) * outgoing))

theorem mem_blockSolutions (weights chosen : List Nat) (target length incoming outgoing : Nat) :
    chosen ∈ blockSolutions weights target length incoming outgoing ↔
      BlockSelection weights chosen ∧
        chosen.sum + incoming = target + (2 ^ length) * outgoing := by
  simp [blockSolutions, mem_allBlockSelections]

def positionWeight (positions : List Nat) : Nat :=
  (positions.map (fun p => 2 ^ p)).sum

def pathBlockEdges (path : List Nat) : List (List Nat) :=
  path.zipWith (fun a b => [a, b]) (path.drop 1)

def connectorBlockEdges (path : List Nat) : List (List Nat) :=
  [path.headD 0] :: (pathBlockEdges path ++ [[path.reverse.headD 0]])

def bridgePath : List Nat := [0, 3, 2, 5, 1, 4]

def closingPath : List Nat := [0, 2, 3, 1, 5, 4, 6]

def pathBlockWeights (path : List Nat) : List Nat :=
  (pathBlockEdges path).map positionWeight

def connectorBlockWeights (path : List Nat) : List Nat :=
  (connectorBlockEdges path).map positionWeight

/-- Entries are ordered by the incoming and outgoing carries: 00, 01, 10, 11. -/
def blockTable (weights : List Nat) (target length : Nat) : List (List (List Nat)) :=
  [blockSolutions weights target length 0 0, blockSolutions weights target length 0 1,
   blockSolutions weights target length 1 0, blockSolutions weights target length 1 1]

set_option maxRecDepth 4096 in
theorem identityZero_blockTable :
    blockTable (pathBlockWeights [0, 4, 3, 1, 2]) 10 5 =
      [[[10]], [], [], [[17, 24]]] := by
  decide

set_option maxRecDepth 4096 in
theorem identityOne_blockTable :
    blockTable (pathBlockWeights [0, 1, 3, 4, 5, 6, 2]) 85 7 =
      [[[3, 10, 24, 48]], [], [], [[48, 96, 68]]] := by
  decide

set_option maxRecDepth 4096 in
theorem bridge_blockTable :
    blockTable (connectorBlockWeights bridgePath) 21 6 =
      [[[9, 12]], [], [], []] := by
  decide

set_option maxRecDepth 4096 in
theorem closing_blockTable :
    blockTable (connectorBlockWeights closingPath) 85 7 =
      [[[5, 80]], [], [], []] := by
  decide

end OpenNotebook
