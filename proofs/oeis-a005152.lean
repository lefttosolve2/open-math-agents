import OMAStatements.S_oeis_a005152

-- Problem: A005152: Rotation distance between binary trees on n nodes.
-- Credit: @sobrien032

/-!
# The maximum rotation distance between binary trees

This proves the upper bound of Daniel Sleator, Robert Tarjan and William Thurston,
*Rotation Distance, Triangulations, and Hyperbolic Geometry* (1988), and the
matching lower bound of Lionel Pournin, *The diameter of associahedra* (2014).

An n-node tree is dual to a triangulation of an (n+2)-gon. The upper bound
routes both trees to a common fan. The lower bound uses Pournin's explicit
pair and boundary deletions. Three finite potentials certify the local
flip counts in the two auxiliary branches. The six starting bounds follow
from boundary deletions, first rotations and short paths on small trees.
-/

section

namespace A005152Finite

open OMA.S_oeis_a005152

deriving instance DecidableEq for BinTree

def code : BinTree → ℕ
  | .leaf => 0
  | .node x y => Nat.pair (code x) (code y) + 1

/-- Every rotation can be made at the root or strictly within one child. -/
def neighbors : BinTree → List BinTree
  | .leaf => []
  | .node l r =>
    (match l with
      | .leaf => []
      | .node a b => [.node a (.node b r)]) ++
    (match r with
      | .leaf => []
      | .node b c => [.node (.node l b) c]) ++
    (neighbors l).map (fun a => .node a r) ++ (neighbors r).map (.node l)

theorem mem_neighbors {t u : BinTree} (h : RotStep t u) : u ∈ neighbors t := by
  induction h with
  | rotRight a b c => simp [neighbors]
  | rotLeft a b c => simp [neighbors]
  | inLeft _ ih => simp [neighbors, ih]
  | inRight _ ih => simp [neighbors, ih]

end A005152Finite

end

section

/-! Boundary deletion for Pournin's rotation-distance lower bound.

Leaves are numbered from the left. Restricting a tree to selected leaves and
suppressing unary nodes sends a rotation to either one rotation or equality.
The count of collapsed rotations gives the deletion inequality in Theorem 3
and Corollary 1 of Lionel Pournin, *The diameter of associahedra*. -/

namespace A005152Lower

open OMA.S_oeis_a005152

def leaves : BinTree → ℕ
  | .leaf => 1
  | .node l r => leaves l + leaves r

theorem leaves_eq_size_succ (t : BinTree) : leaves t = t.size + 1 := by
  induction t with
  | leaf => rfl
  | node l r hl hr => simp only [leaves, BinTree.size, hl, hr]; omega

theorem step_leaves {x y : BinTree} (h : RotStep x y) : leaves x = leaves y := by
  induction h with
  | rotRight => simp [leaves, Nat.add_assoc]
  | rotLeft => simp [leaves, Nat.add_assoc]
  | inLeft _ ih => simp [leaves, ih]
  | inRight _ ih => simp [leaves, ih]

def join : Option BinTree → Option BinTree → Option BinTree
  | none, r => r
  | some l, none => some l
  | some l, some r => some (.node l r)

def restrict (keep : ℕ → Bool) : BinTree → ℕ → Option BinTree
  | .leaf, offset => if keep offset then some .leaf else none
  | .node l r, offset =>
      join (restrict keep l offset) (restrict keep r (offset + leaves l))

def OptionalStep (u v : Option BinTree) : Prop :=
  u = v ∨ ∃ a b, u = some a ∧ v = some b ∧ RotStep a b

private theorem optional_right (a b c : Option BinTree) :
    OptionalStep (join (join a b) c) (join a (join b c)) := by
  cases a <;> cases b <;> cases c <;> first
  | exact Or.inl rfl
  | exact Or.inr ⟨_, _, rfl, rfl, .rotRight _ _ _⟩

private theorem optional_left (a b c : Option BinTree) :
    OptionalStep (join a (join b c)) (join (join a b) c) := by
  cases a <;> cases b <;> cases c <;> first
  | exact Or.inl rfl
  | exact Or.inr ⟨_, _, rfl, rfl, .rotLeft _ _ _⟩

private theorem optional_join_left {a b : Option BinTree} (c : Option BinTree)
    (h : OptionalStep a b) : OptionalStep (join a c) (join b c) := by
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  · exact Or.inl rfl
  · cases c with
    | none => exact Or.inr ⟨_, _, rfl, rfl, h⟩
    | some _ => exact Or.inr ⟨_, _, rfl, rfl, .inLeft h⟩

private theorem optional_join_right (c : Option BinTree) {a b : Option BinTree}
    (h : OptionalStep a b) : OptionalStep (join c a) (join c b) := by
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  · exact Or.inl rfl
  · cases c with
    | none => exact Or.inr ⟨_, _, rfl, rfl, h⟩
    | some _ => exact Or.inr ⟨_, _, rfl, rfl, .inRight h⟩

theorem restrict_step (keep : ℕ → Bool) {x y : BinTree} (h : RotStep x y) (offset : ℕ) :
    OptionalStep (restrict keep x offset) (restrict keep y offset) := by
  induction h generalizing offset with
  | rotRight a b c =>
    simpa only [restrict, leaves, Nat.add_assoc] using optional_right
      (restrict keep a offset) (restrict keep b (offset + leaves a))
      (restrict keep c (offset + (leaves a + leaves b)))
  | rotLeft a b c =>
    simpa only [restrict, leaves, Nat.add_assoc] using optional_left
      (restrict keep a offset) (restrict keep b (offset + leaves a))
      (restrict keep c (offset + (leaves a + leaves b)))
  | inLeft h ih =>
    simp only [restrict, step_leaves h]
    exact optional_join_left _ (ih offset)
  | inRight _ ih =>
    exact optional_join_right _ (ih _)

def keepLeaves (keep : ℕ → Bool) (t : BinTree) : BinTree :=
  (restrict keep t 0).getD .leaf

theorem keepLeaves_step (keep : ℕ → Bool) {a b : BinTree} (h : RotStep a b) :
    keepLeaves keep a = keepLeaves keep b ∨ RotStep (keepLeaves keep a) (keepLeaves keep b) := by
  rcases restrict_step keep h 0 with he | ⟨x, y, hx, hy, hs⟩
  · exact Or.inl (congrArg (fun v : Option BinTree => v.getD .leaf) he)
  · right
    simpa only [keepLeaves, hx, hy, Option.getD_some] using hs

/-- A path of length `k` with exactly `c` rotations collapsed by the projection. -/
inductive Counted (project : BinTree → BinTree) : ℕ → ℕ → BinTree → BinTree → Prop
  | refl (t : BinTree) : Counted project 0 0 t t
  | retained {k c : ℕ} {t u v : BinTree} : RotStep t u →
      project t ≠ project u → Counted project k c u v → Counted project (k + 1) c t v
  | collapsed {k c : ℕ} {t u v : BinTree} : RotStep t u →
      project t = project u → Counted project k c u v → Counted project (k + 1) (c + 1) t v

theorem exists_counted (project : BinTree → BinTree) {k : ℕ} {x y : BinTree}
    (h : RotSteps k x y) : ∃ c, Counted project k c x y := by
  induction h with
  | refl t => exact ⟨0, .refl t⟩
  | step _ _ ih =>
    obtain ⟨c, hc⟩ := ih
    rename_i t u v ht _
    by_cases he : project t = project u
    · exact ⟨c + 1, .collapsed ht he hc⟩
    · exact ⟨c, .retained ht he hc⟩

theorem projected_path (project : BinTree → BinTree)
    (hp : ∀ {x y}, RotStep x y → project x = project y ∨ RotStep (project x) (project y))
    {k c : ℕ} {x y : BinTree} (path : Counted project k c x y) :
    ∃ j, j + c = k ∧ RotSteps j (project x) (project y) := by
  induction path with
  | refl t => exact ⟨0, rfl, .refl _⟩
  | retained h he _ ih =>
    obtain ⟨j, hj, hp'⟩ := ih
    exact ⟨j + 1, by omega, .step ((hp h).resolve_left he) hp'⟩
  | collapsed _ he _ ih =>
    obtain ⟨j, hj, hp'⟩ := ih
    exact ⟨j, by omega, he ▸ hp'⟩

theorem deletion_bound (keep : ℕ → Bool) {k c : ℕ} {x y : BinTree}
    (path : Counted (keepLeaves keep) k c x y) :
    rotDist (keepLeaves keep x) (keepLeaves keep y) + c ≤ k := by
  obtain ⟨j, hj, h⟩ := projected_path _ (keepLeaves_step keep) path
  have hdist : rotDist (keepLeaves keep x) (keepLeaves keep y) ≤ j := Nat.sInf_le h
  omega

theorem geodesic_deletion_bound (keep : ℕ → Bool) {c : ℕ} {x y : BinTree}
    (path : Counted (keepLeaves keep) (rotDist x y) c x y) :
    rotDist (keepLeaves keep x) (keepLeaves keep y) + c ≤ rotDist x y :=
  deletion_bound keep path

end A005152Lower

end

section

namespace A005152Weighted

open OMA.S_oeis_a005152 A005152Lower A005152Finite

def hit (project : BinTree → BinTree) (x y : BinTree) : ℕ :=
  if project x = project y then 1 else 0

def eraseFirst := keepLeaves (fun i => decide (i ≠ 0))
def eraseSecond := keepLeaves (fun i => decide (i ≠ 1))
def eraseSecondThird := keepLeaves (fun i => decide (i ≠ 1 ∧ i ≠ 2))
def keepFirstFour := keepLeaves (fun i => decide (i < 4))

/-- A sparse potential indexed by integer keys. A matching key yields its
weight only after the associated tree has also been checked for equality. -/
inductive Table where
  | empty
  | row (key : ℕ) (tree : BinTree) (weight : ℕ) (low high : Table)

def Table.find (index : ℕ) (tree : BinTree) : Table → ℕ
  | .empty => 0
  | .row key t d low high =>
    if index < key then low.find index tree
    else if key < index then high.find index tree
    else if tree = t then d else 0

def val (rows : Table) (t : BinTree) : ℕ := rows.find (code t) t

def validPart (rows : Table) (cost : BinTree → BinTree → ℕ) : Table → Bool
  | .empty => true
  | .row _ t d low high =>
    ((neighbors t).all fun u => decide (d ≤ cost t u + val rows u)) &&
      validPart rows cost low && validPart rows cost high

def valid (rows : Table) (cost : BinTree → BinTree → ℕ) : Bool := validPart rows cost rows

theorem val_step {rows : Table} {cost : BinTree → BinTree → ℕ}
    (h : valid rows cost = true) {t u : BinTree} (e : RotStep t u) :
    val rows t ≤ cost t u + val rows u := by
  have walk (part : Table) (ok : validPart rows cost part = true) :
      part.find (code t) t ≤ cost t u + val rows u := by
    induction part with
    | empty => exact Nat.zero_le _
    | row key s d low high hl hh =>
      simp only [validPart, Bool.and_eq_true] at ok
      unfold Table.find
      split
      · exact hl ok.1.2
      split
      · exact hh ok.2
      split
      · rename_i he
        subst s
        exact of_decide_eq_true (List.all_eq_true.mp ok.1.1 u (mem_neighbors e))
      · exact Nat.zero_le _
  exact walk rows h


def weightB (x y : BinTree) : ℕ := hit eraseSecondThird x y + 4 * hit eraseFirst x y
def weightC (x y : BinTree) : ℕ := hit eraseSecond x y + 2 * hit eraseFirst x y

end A005152Weighted

end

section

namespace A005152Weighted

open OMA.S_oeis_a005152


def startB : BinTree := (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node .leaf .leaf)))
def goalB : BinTree := (.node .leaf (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf))
private def rowsB : Table :=
  (.row 197 (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf .leaf))) 2
    (.row 51 (.node (.node .leaf .leaf) (.node (.node .leaf (.node .leaf .leaf)) .leaf)) 7
      (.row 22 (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) (.node .leaf .leaf)) 6
        (.row 15 (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf (.node .leaf .leaf))) 7
          (.row 12 (.node (.node .leaf (.node .leaf .leaf)) (.node (.node .leaf .leaf) .leaf)) 8
            (.row 9 (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node .leaf .leaf))) 8 .empty .empty)
            .empty)
          (.row 18 (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node .leaf .leaf))) 6
            (.row 16 (.node (.node (.node .leaf .leaf) .leaf) (.node (.node .leaf .leaf) .leaf)) 7 .empty .empty)
            .empty))
        (.row 37 (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)))) 3
          (.row 32 (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) (.node .leaf .leaf)) 5
            (.row 27 (.node (.node .leaf .leaf) (.node .leaf (.node .leaf (.node .leaf .leaf)))) 7 .empty .empty)
            .empty)
          (.row 43 (.node (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))) .leaf) 7 .empty .empty)))
      (.row 112 (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) (.node .leaf .leaf)) 6
        (.row 73 (.node (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf)) .leaf) 8
          (.row 65 (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf))) 1
            (.row 58 (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) (.node .leaf .leaf)) 8 .empty .empty)
            .empty)
          (.row 102 (.node (.node .leaf .leaf) (.node .leaf (.node (.node .leaf .leaf) .leaf))) 7 .empty .empty))
        (.row 171 (.node (.node .leaf .leaf) (.node (.node (.node .leaf .leaf) .leaf) .leaf)) 6
          (.row 133 (.node (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) .leaf)) .leaf) 6
            (.row 122 (.node .leaf (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) .leaf))) 3 .empty .empty)
            .empty)
          (.row 184 (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) (.node .leaf .leaf)) 7 .empty .empty))))
    (.row 2551 (.node (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) .leaf)) .leaf) 5
      (.row 677 (.node .leaf (.node .leaf (.node .leaf (.node .leaf (.node .leaf .leaf))))) 2
        (.row 307 (.node (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf))) .leaf) 6
          (.row 290 (.node .leaf (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf)))) 1
            (.row 211 (.node (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf .leaf)) .leaf) 7 .empty .empty)
            .empty)
          (.row 463 (.node (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) .leaf) .leaf) 6
            (.row 442 (.node .leaf (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) .leaf)) 2 .empty .empty)
            .empty))
        (.row 993 (.node (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) .leaf) .leaf) 5
          (.row 962 (.node .leaf (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) .leaf)) 1
            (.row 703 (.node (.node .leaf (.node .leaf (.node .leaf (.node .leaf .leaf)))) .leaf) 5 .empty .empty)
            .empty)
          (.row 2501 (.node .leaf (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) .leaf))) 2 .empty .empty)))
      (.row 12433 (.node (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf) .leaf) 6
        (.row 10202 (.node .leaf (.node .leaf (.node .leaf (.node (.node .leaf .leaf) .leaf)))) 2
          (.row 3307 (.node (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) .leaf) .leaf) 8
            (.row 3250 (.node .leaf (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) .leaf)) 1 .empty .empty)
            .empty)
          (.row 10303 (.node (.node .leaf (.node .leaf (.node (.node .leaf .leaf) .leaf))) .leaf) 4 .empty .empty))
        (.row 33490 (.node .leaf (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) .leaf)) 2
          (.row 29071 (.node (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) .leaf)) .leaf) 6
            (.row 28901 (.node .leaf (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) .leaf))) 1 .empty .empty)
            .empty)
          (.row 33673 (.node (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) .leaf) .leaf) 7 .empty .empty)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem validB : valid rowsB (weightB) = true := by decide +kernel

theorem potentialB : ∃ f : BinTree → ℕ,
    (∀ {x y}, RotStep x y → f x ≤ (weightB) x y + f y) ∧
    8 + f goalB ≤ f startB :=
  ⟨val rowsB, (fun h => val_step validB h), by decide +kernel⟩


def startC : BinTree := (.node (.node (.node .leaf .leaf) .leaf) .leaf)
def goalC : BinTree := (.node .leaf (.node (.node .leaf .leaf) .leaf))
private def rowsC : Table :=
  (.row 7 (.node (.node .leaf (.node .leaf .leaf)) .leaf) 2
    (.row 5 (.node .leaf (.node .leaf (.node .leaf .leaf))) 1
      (.row 4 (.node (.node .leaf .leaf) (.node .leaf .leaf)) 4 .empty .empty)
      .empty)
    (.row 13 (.node (.node (.node .leaf .leaf) .leaf) .leaf) 4 .empty .empty))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem validC : valid rowsC (weightC) = true := by decide +kernel

theorem potentialC : ∃ f : BinTree → ℕ,
    (∀ {x y}, RotStep x y → f x ≤ (weightC) x y + f y) ∧
    4 + f goalC ≤ f startC :=
  ⟨val rowsC, (fun h => val_step validC h), by decide +kernel⟩


def startEnd : BinTree := (.node (.node .leaf (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf)) .leaf)
def goalEnd : BinTree := (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node .leaf (.node .leaf .leaf))))
private def rowsEnd : Table :=
  (.row 5403 (.node (.node (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf)) .leaf) .leaf) 3
    (.row 241 (.node (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf (.node .leaf .leaf))) .leaf) 3
      (.row 91 (.node (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node .leaf .leaf))) .leaf) 3
        (.row 44 (.node (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))) (.node .leaf .leaf)) 2
          (.row 24 (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) (.node (.node .leaf .leaf) .leaf)) 2
            (.row 20 (.node (.node (.node .leaf .leaf) .leaf) (.node (.node .leaf .leaf) (.node .leaf .leaf))) 1
              (.row 19 (.node (.node .leaf (.node .leaf .leaf)) (.node (.node .leaf .leaf) (.node .leaf .leaf))) 1 .empty .empty)
              (.row 23 (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) (.node .leaf (.node .leaf .leaf))) 1 .empty .empty))
            (.row 34 (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) (.node (.node .leaf .leaf) .leaf)) 2
              (.row 33 (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) (.node .leaf (.node .leaf .leaf))) 1 .empty .empty)
              (.row 38 (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)))) 1 .empty .empty)))
          (.row 60 (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) (.node (.node .leaf .leaf) .leaf)) 2
            (.row 53 (.node (.node (.node .leaf .leaf) .leaf) (.node (.node .leaf (.node .leaf .leaf)) .leaf)) 2
              (.row 52 (.node (.node .leaf (.node .leaf .leaf)) (.node (.node .leaf (.node .leaf .leaf)) .leaf)) 2 .empty .empty)
              (.row 59 (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) (.node .leaf (.node .leaf .leaf))) 1 .empty .empty))
            (.row 74 (.node (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf)) (.node .leaf .leaf)) 2
              (.row 66 (.node (.node .leaf .leaf) (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf))) 2 .empty .empty)
              (.row 82 (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node .leaf .leaf)))) 1 .empty .empty))))
        (.row 157 (.node (.node (.node .leaf (.node .leaf .leaf)) (.node (.node .leaf .leaf) .leaf)) .leaf) 3
          (.row 114 (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) (.node (.node .leaf .leaf) .leaf)) 2
            (.row 104 (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf (.node (.node .leaf .leaf) .leaf))) 1
              (.row 103 (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node (.node .leaf .leaf) .leaf))) 1 .empty .empty)
              (.row 113 (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) (.node .leaf (.node .leaf .leaf))) 1 .empty .empty))
            (.row 134 (.node (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) .leaf)) (.node .leaf .leaf)) 3
              (.row 123 (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) .leaf))) 2 .empty .empty)
              (.row 145 (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node (.node .leaf .leaf) .leaf))) 2 .empty .empty)))
          (.row 186 (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) (.node (.node .leaf .leaf) .leaf)) 2
            (.row 173 (.node (.node (.node .leaf .leaf) .leaf) (.node (.node (.node .leaf .leaf) .leaf) .leaf)) 2
              (.row 172 (.node (.node .leaf (.node .leaf .leaf)) (.node (.node (.node .leaf .leaf) .leaf) .leaf)) 2 .empty .empty)
              (.row 185 (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) (.node .leaf (.node .leaf .leaf))) 1 .empty .empty))
            (.row 212 (.node (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf .leaf)) (.node .leaf .leaf)) 2
              (.row 198 (.node (.node .leaf .leaf) (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf .leaf))) 2 .empty .empty)
              (.row 226 (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf (.node .leaf .leaf)))) 1 .empty .empty)))))
      (.row 1057 (.node (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) (.node .leaf .leaf)) .leaf) 3
        (.row 464 (.node (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) .leaf) (.node .leaf .leaf)) 2
          (.row 308 (.node (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf))) (.node .leaf .leaf)) 2
            (.row 273 (.node (.node (.node (.node .leaf .leaf) .leaf) (.node (.node .leaf .leaf) .leaf)) .leaf) 3
              (.row 257 (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) (.node (.node .leaf .leaf) .leaf))) 2 .empty .empty)
              (.row 291 (.node (.node .leaf .leaf) (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf)))) 1 .empty .empty))
            (.row 343 (.node (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node .leaf .leaf))) .leaf) 4
              (.row 325 (.node .leaf (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node .leaf .leaf)))) 1 .empty .empty)
              (.row 443 (.node (.node .leaf .leaf) (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) .leaf)) 3 .empty .empty)))
          (.row 757 (.node (.node (.node .leaf .leaf) (.node .leaf (.node .leaf (.node .leaf .leaf)))) .leaf) 3
            (.row 507 (.node (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) (.node .leaf .leaf)) .leaf) 3
              (.row 485 (.node .leaf (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) (.node .leaf .leaf))) 2 .empty .empty)
              (.row 704 (.node (.node .leaf (.node .leaf (.node .leaf (.node .leaf .leaf)))) (.node .leaf .leaf)) 2 .empty .empty))
            (.row 994 (.node (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) .leaf) (.node .leaf .leaf)) 2
              (.row 963 (.node (.node .leaf .leaf) (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) .leaf)) 3 .empty .empty)
              (.row 1025 (.node .leaf (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) (.node .leaf .leaf))) 2 .empty .empty))))
        (.row 2653 (.node (.node (.node .leaf .leaf) (.node (.node .leaf (.node .leaf .leaf)) .leaf)) .leaf) 4
          (.row 1893 (.node (.node (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))) .leaf) .leaf) 3
            (.row 1407 (.node (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)))) .leaf) 3
              (.row 1370 (.node .leaf (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))))) 1 .empty .empty)
              (.row 1850 (.node .leaf (.node (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))) .leaf)) 3 .empty .empty))
            (.row 2552 (.node (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) .leaf)) (.node .leaf .leaf)) 3
              (.row 2502 (.node (.node .leaf .leaf) (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) .leaf))) 2 .empty .empty)
              (.row 2602 (.node .leaf (.node (.node .leaf .leaf) (.node (.node .leaf (.node .leaf .leaf)) .leaf))) 2 .empty .empty)))
          (.row 3423 (.node (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) (.node .leaf .leaf)) .leaf) 3
            (.row 3308 (.node (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) .leaf) (.node .leaf .leaf)) 2
              (.row 3251 (.node (.node .leaf .leaf) (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) .leaf)) 3 .empty .empty)
              (.row 3365 (.node .leaf (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) (.node .leaf .leaf))) 2 .empty .empty))
            (.row 4291 (.node (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf))) .leaf) 4
              (.row 4226 (.node .leaf (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf)))) 2 .empty .empty)
              (.row 5330 (.node .leaf (.node (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf .leaf)) .leaf)) 3 .empty .empty))))))
    (.row 214833 (.node (.node (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) .leaf) .leaf) .leaf) 3
      (.row 29413 (.node (.node (.node .leaf .leaf) (.node (.node (.node .leaf .leaf) .leaf) .leaf)) .leaf) 4
        (.row 12657 (.node (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) (.node .leaf .leaf)) .leaf) 3
          (.row 10507 (.node (.node (.node .leaf .leaf) (.node .leaf (.node (.node .leaf .leaf) .leaf))) .leaf) 3
            (.row 10304 (.node (.node .leaf (.node .leaf (.node (.node .leaf .leaf) .leaf))) (.node .leaf .leaf)) 3
              (.row 10203 (.node (.node .leaf .leaf) (.node .leaf (.node .leaf (.node (.node .leaf .leaf) .leaf)))) 1 .empty .empty)
              (.row 10405 (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node (.node .leaf .leaf) .leaf)))) 1 .empty .empty))
            (.row 12434 (.node (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf) (.node .leaf .leaf)) 2
              (.row 12323 (.node (.node .leaf .leaf) (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf)) 3 .empty .empty)
              (.row 12545 (.node .leaf (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) (.node .leaf .leaf))) 3 .empty .empty)))
          (.row 17823 (.node (.node (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) .leaf)) .leaf) .leaf) 4
            (.row 15007 (.node (.node .leaf (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) .leaf))) .leaf) 3
              (.row 14885 (.node .leaf (.node .leaf (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) .leaf)))) 2 .empty .empty)
              (.row 17690 (.node .leaf (.node (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) .leaf)) .leaf)) 3 .empty .empty))
            (.row 29072 (.node (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) .leaf)) (.node .leaf .leaf)) 3
              (.row 28902 (.node (.node .leaf .leaf) (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) .leaf))) 2 .empty .empty)
              (.row 29242 (.node .leaf (.node (.node .leaf .leaf) (.node (.node (.node .leaf .leaf) .leaf) .leaf))) 2 .empty .empty))))
        (.row 44733 (.node (.node (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf .leaf)) .leaf) .leaf) 3
          (.row 34041 (.node (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) (.node .leaf .leaf)) .leaf) 3
            (.row 33674 (.node (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) .leaf) (.node .leaf .leaf)) 2
              (.row 33491 (.node (.node .leaf .leaf) (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) .leaf)) 3 .empty .empty)
              (.row 33857 (.node .leaf (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) (.node .leaf .leaf))) 2 .empty .empty))
            (.row 39007 (.node (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf .leaf))) .leaf) 4
              (.row 38810 (.node .leaf (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf .leaf)))) 2 .empty .empty)
              (.row 44522 (.node .leaf (.node (.node (.node (.node .leaf .leaf) .leaf) (.node .leaf .leaf)) .leaf)) 3 .empty .empty)))
          (.row 94557 (.node (.node (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf))) .leaf) .leaf) 3
            (.row 84391 (.node (.node .leaf (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf)))) .leaf) 4
              (.row 84101 (.node .leaf (.node .leaf (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf))))) 1 .empty .empty)
              (.row 94250 (.node .leaf (.node (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf))) .leaf)) 4 .empty .empty))
            (.row 195807 (.node (.node .leaf (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) .leaf)) .leaf) 4
              (.row 195365 (.node .leaf (.node .leaf (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) .leaf))) 3 .empty .empty)
              (.row 214370 (.node .leaf (.node (.node (.node (.node .leaf .leaf) (.node .leaf .leaf)) .leaf) .leaf)) 3 .empty .empty)))))
      (.row 104080805 (.node .leaf (.node .leaf (.node .leaf (.node .leaf (.node (.node .leaf .leaf) .leaf))))) 1
        (.row 6255002 (.node .leaf (.node .leaf (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) .leaf)))) 2
          (.row 925445 (.node .leaf (.node .leaf (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) .leaf))) 3
            (.row 494210 (.node .leaf (.node (.node .leaf (.node .leaf (.node .leaf (.node .leaf .leaf)))) .leaf)) 3
              (.row 459007 (.node (.node .leaf (.node .leaf (.node .leaf (.node .leaf (.node .leaf .leaf))))) .leaf) 3 .empty .empty)
              (.row 494913 (.node (.node (.node .leaf (.node .leaf (.node .leaf (.node .leaf .leaf)))) .leaf) .leaf) 3 .empty .empty))
            (.row 986050 (.node .leaf (.node (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) .leaf) .leaf)) 3
              (.row 926407 (.node (.node .leaf (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) .leaf)) .leaf) 4 .empty .empty)
              (.row 987043 (.node (.node (.node (.node .leaf (.node .leaf (.node .leaf .leaf))) .leaf) .leaf) .leaf) 3 .empty .empty)))
          (.row 10562501 (.node .leaf (.node .leaf (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) .leaf))) 3
            (.row 6507602 (.node .leaf (.node (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) .leaf)) .leaf)) 4
              (.row 6257503 (.node (.node .leaf (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) .leaf))) .leaf) 4 .empty .empty)
              (.row 6510153 (.node (.node (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) .leaf)) .leaf) .leaf) 4 .empty .empty))
            (.row 10936250 (.node .leaf (.node (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) .leaf) .leaf)) 3
              (.row 10565751 (.node (.node .leaf (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) .leaf)) .leaf) 4 .empty .empty)
              (.row 10939557 (.node (.node (.node (.node (.node .leaf (.node .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) 3 .empty .empty))))
        (.row 835267802 (.node .leaf (.node .leaf (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) .leaf)))) 2
          (.row 151831685 (.node .leaf (.node .leaf (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf))) 3
            (.row 106151810 (.node .leaf (.node (.node .leaf (.node .leaf (.node (.node .leaf .leaf) .leaf))) .leaf)) 3
              (.row 104091007 (.node (.node .leaf (.node .leaf (.node .leaf (.node (.node .leaf .leaf) .leaf)))) .leaf) 3 .empty .empty)
              (.row 106162113 (.node (.node (.node .leaf (.node .leaf (.node (.node .leaf .leaf) .leaf))) .leaf) .leaf) 4 .empty .empty))
            (.row 154579490 (.node .leaf (.node (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf) .leaf)) 4
              (.row 151844007 (.node (.node .leaf (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf)) .leaf) 5 .empty .empty)
              (.row 154591923 (.node (.node (.node (.node .leaf (.node (.node .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) 3 .empty .empty)))
          (.row 1121580101 (.node .leaf (.node .leaf (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) .leaf))) 3
            (.row 845123042 (.node .leaf (.node (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) .leaf)) .leaf)) 4
              (.row 835296703 (.node (.node .leaf (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) .leaf))) .leaf) 4 .empty .empty)
              (.row 845152113 (.node (.node (.node .leaf (.node (.node (.node .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) 4 .empty .empty))
            (.row 1133870930 (.node .leaf (.node (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) 3
              (.row 1121613591 (.node (.node .leaf (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) 4 .empty .empty)
              (.row 1133904603 (.node (.node (.node (.node (.node (.node .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) 3 .empty .empty)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem validEnd : valid rowsEnd (hit keepFirstFour) = true := by decide +kernel

theorem potentialEnd : ∃ f : BinTree → ℕ,
    (∀ {x y}, RotStep x y → f x ≤ (hit keepFirstFour) x y + f y) ∧
    5 + f goalEnd ≤ f startEnd :=
  ⟨val rowsEnd, (fun h => val_step validEnd h), by decide +kernel⟩

end A005152Weighted

end

section

namespace A005152Transfer

open OMA.S_oeis_a005152 A005152Lower

abbrev Mask := ℕ → Bool
def both (k u : Mask) (i : ℕ) : Bool := k i && u i

def Hit (m : Mask) (s len : ℕ) : Prop := ∃ i, s ≤ i ∧ i < s + len ∧ m i = true

/-- In the enclosing range, any interval meeting both masks meets their intersection. -/
def Separates (k u : Mask) (lo hi : ℕ) : Prop :=
  ∀ s len, lo ≤ s → s + len ≤ hi → Hit k s len → Hit u s len → Hit (both k u) s len

theorem Separates.sub {k u : Mask} {lo hi a b : ℕ} (h : Separates k u lo hi)
    (ha : lo ≤ a) (hb : b ≤ hi) : Separates k u a b :=
  fun s len hs he => h s len (ha.trans hs) (he.trans hb)

private theorem join_some {a b : Option BinTree} : join a b ≠ none ↔ a ≠ none ∨ b ≠ none := by
  cases a <;> cases b <;> simp [join]

theorem restrict_hit (m : Mask) (t : BinTree) (o : ℕ) :
    restrict m t o ≠ none ↔ Hit m o (leaves t) := by
  induction t generalizing o with
  | leaf =>
    simp only [restrict, leaves, Hit]
    constructor
    · intro h
      refine ⟨o, by omega, by omega, ?_⟩
      split at h <;> simp_all
    · rintro ⟨i, h1, h2, hi⟩
      have : i = o := by omega
      simp [← this, hi]
  | node l r hl hr =>
    rw [restrict, join_some, hl, hr]
    simp only [Hit, leaves]
    constructor
    · rintro (⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩) <;> exact ⟨i, by omega, by omega, h3⟩
    · rintro ⟨i,h1,h2,h3⟩
      by_cases h : i < o + leaves l
      · exact Or.inl ⟨i,h1,h,h3⟩
      · exact Or.inr ⟨i,by omega,by omega,h3⟩

private theorem tree_assoc_ne (a b c : BinTree) :
    BinTree.node (.node a b) c ≠ .node a (.node b c) := by
  intro h
  have he := congrArg BinTree.size (BinTree.node.inj h).1
  simp only [BinTree.size] at he
  omega

private theorem join_assoc_ne (a b c : Option BinTree) :
    join (join a b) c ≠ join a (join b c) ↔ a ≠ none ∧ b ≠ none ∧ c ≠ none := by
  cases a <;> cases b <;> cases c <;> try (simp [join]; done)
  rename_i x y z
  constructor
  · intro _; simp
  · intro _ he; exact tree_assoc_ne x y z (Option.some.inj he)

private theorem joinL (c : Option BinTree) {a b : Option BinTree} (h : OptionalStep a b) :
    join a c ≠ join b c ↔ a ≠ b := by
  rcases h with rfl | ⟨x,y,rfl,rfl,_⟩
  · simp
  · cases c <;> simp [join]

private theorem joinR (c : Option BinTree) {a b : Option BinTree} (h : OptionalStep a b) :
    join c a ≠ join c b ↔ a ≠ b := by
  rcases h with rfl | ⟨x,y,rfl,rfl,_⟩
  · simp
  · cases c <;> simp [join]

def Active (m : Mask) (x y : BinTree) (o : ℕ) : Prop := restrict m x o ≠ restrict m y o

private theorem active_root (m : Mask) (a b c : BinTree) (o : ℕ) :
    Active m (.node (.node a b) c) (.node a (.node b c)) o ↔
      Hit m o (leaves a) ∧ Hit m (o+leaves a) (leaves b) ∧
      Hit m (o+(leaves a+leaves b)) (leaves c) := by
  simp only [Active, restrict, leaves, Nat.add_assoc, join_assoc_ne, restrict_hit]

private theorem activeL (m : Mask) {x y : BinTree} (e : RotStep x y) (z : BinTree) (o : ℕ) :
    Active m (.node x z) (.node y z) o ↔ Active m x y o := by
  simp only [Active, restrict, step_leaves e]
  exact joinL _ (restrict_step m e o)

private theorem activeR (m : Mask) {x y : BinTree} (e : RotStep x y) (z : BinTree) (o : ℕ) :
    Active m (.node z x) (.node z y) o ↔ Active m x y (o+leaves z) :=
  joinR _ (restrict_step m e _)

private theorem active_root_inter (k u : Mask) (a b c : BinTree) (o : ℕ)
    (hc : Separates k u o (o+(leaves a + leaves b + leaves c)))
    (hk : Active k (.node (.node a b) c) (.node a (.node b c)) o)
    (hu : Active u (.node (.node a b) c) (.node a (.node b c)) o) :
    Active (both k u) (.node (.node a b) c) (.node a (.node b c)) o := by
  obtain ⟨ka,kb,kc⟩ := (active_root ..).mp hk
  obtain ⟨ua,ub,uc⟩ := (active_root ..).mp hu
  exact (active_root ..).mpr ⟨hc _ _ (by omega) (by omega) ka ua,
    hc _ _ (by omega) (by omega) kb ub, hc _ _ (by omega) (by omega) kc uc⟩

theorem active_intersection (k u : Mask) {x y : BinTree} (e : RotStep x y) (o : ℕ)
    (hc : Separates k u o (o+leaves x)) (hk : Active k x y o) (hu : Active u x y o) :
    Active (both k u) x y o := by
  induction e generalizing o with
  | rotRight a b c => exact active_root_inter k u a b c o hc hk hu
  | rotLeft a b c =>
    exact (active_root_inter k u a b c o (by simpa [leaves, Nat.add_assoc] using hc)
      (Ne.symm hk) (Ne.symm hu)).symm
  | inLeft e ih =>
    apply (activeL _ e _ _).mpr
    apply ih _ (hc.sub le_rfl (by simp only [leaves]; omega))
    · exact (activeL _ e _ _).mp hk
    · exact (activeL _ e _ _).mp hu
  | inRight e ih =>
    apply (activeR _ e _ _).mpr
    apply ih _ (hc.sub (by omega) (by simp only [leaves]; omega))
    · exact (activeR _ e _ _).mp hk
    · exact (activeR _ e _ _).mp hu

theorem keep_active (m : Mask) {x y : BinTree} (e : RotStep x y) :
    keepLeaves m x ≠ keepLeaves m y ↔ Active m x y 0 := by
  rcases restrict_step m e 0 with he | ⟨a,b,ha,hb,_⟩ <;> simp [keepLeaves, Active, *]

theorem collapse_transfer (k u : Mask) {x y : BinTree} (e : RotStep x y)
    (hc : Separates k u 0 (leaves x)) (hk : keepLeaves k x ≠ keepLeaves k y)
    (hb : keepLeaves (both k u) x = keepLeaves (both k u) y) :
    keepLeaves u x = keepLeaves u y := by
  by_contra hu
  apply (keep_active _ e).mpr _ hb
  exact active_intersection _ _ e 0 (by simpa using hc) ((keep_active _ e).mp hk)
    ((keep_active _ e).mp hu)

end A005152Transfer

namespace A005152Transfer

open OMA.S_oeis_a005152 A005152Lower

/-- The index of the next original leaf in the sequence of kept leaves. -/
def rank (k : Mask) (i : ℕ) : ℕ := Nat.count (fun j => k j = true) i

def pulled (k v : Mask) (i : ℕ) : Bool := k i && v (rank k i)

def survivors : Option BinTree → ℕ
  | none => 0
  | some t => leaves t

private theorem survivors_join (a b : Option BinTree) :
    survivors (join a b) = survivors a + survivors b := by
  cases a <;> cases b <;> simp [join,survivors,leaves]

theorem rank_survivors (k : Mask) (t : BinTree) (o : ℕ) :
    rank k (o+leaves t) = rank k o + survivors (restrict k t o) := by
  induction t generalizing o with
  | leaf => cases h : k o <;> simp [rank, leaves, Nat.count_succ, restrict, survivors, h]
  | node l r il ir =>
    simp only [leaves, restrict, survivors_join]
    rw [← Nat.add_assoc, ir, il, Nat.add_assoc]

private theorem join_none (a : Option BinTree) : join a none = a := by cases a <;> rfl

private theorem bind_join (v : Mask) (a b : Option BinTree) (o : ℕ) :
    (join a b).bind (fun t => restrict v t o) = join (a.bind (fun t => restrict v t o))
      (b.bind (fun t => restrict v t (o+survivors a))) := by
  cases a <;> cases b <;> try rfl
  exact (join_none _).symm

theorem restrict_compose (k v : Mask) (t : BinTree) (o : ℕ) :
    (restrict k t o).bind (fun u => restrict v u (rank k o)) = restrict (pulled k v) t o := by
  induction t generalizing o with
  | leaf => cases h : k o <;> simp [restrict, pulled, h]
  | node l r il ir =>
    simp only [restrict, bind_join, ← rank_survivors, il, ir]

theorem keep_compose (k v : Mask) (t : BinTree) :
    keepLeaves v (keepLeaves k t) = keepLeaves (pulled k v) t := by
  unfold keepLeaves
  rw [← restrict_compose]
  have hr : rank k 0 = 0 := rfl
  rw [hr]
  cases restrict k t 0 with
  | none => cases hv : v 0 <;> simp [restrict, hv]
  | some t' => rfl

theorem restrict_congr_interval {k u : Mask} (t : BinTree) (o : ℕ)
    (h : ∀ i, o ≤ i → i < o+leaves t → k i = u i) : restrict k t o = restrict u t o := by
  induction t generalizing o with
  | leaf => simp [restrict, h o le_rfl (by simp [leaves])]
  | node l r il ir =>
    simp only [leaves] at h
    simp only [restrict]
    rw [il o (by intro i ha hb; exact h i ha (by omega)),
      ir _ (by intro i ha hb; exact h i (by omega) (by omega))]

/-- A compressed mask and its original-index counterpart produce the same tree. -/
theorem keep_compose_of_rank (k v u : Mask) (t : BinTree)
    (h : ∀ i, i < leaves t → k i = true → v (rank k i) = u i) :
    keepLeaves v (keepLeaves k t) = keepLeaves (both k u) t := by
  rw [keep_compose]
  unfold keepLeaves
  congr 1
  apply restrict_congr_interval
  intro i _ hi
  simp only [Nat.zero_add] at hi
  cases hk : k i with
  | false => simp [pulled, both, hk]
  | true => simp [pulled, both, hk, h i hi hk]

end A005152Transfer

namespace A005152Transfer

open OMA.S_oeis_a005152 A005152Lower

/-- A rotation path, listing the vertex reached after each edge. -/
inductive Trace : BinTree → List BinTree → BinTree → Prop
  | nil (x : BinTree) : Trace x [] x
  | cons {x y z : BinTree} {xs : List BinTree} : RotStep x y → Trace y xs z → Trace x (y::xs) z

theorem trace_of_steps {k : ℕ} {x y : BinTree} (p : RotSteps k x y) :
    ∃ xs, xs.length = k ∧ Trace x xs y := by
  induction p with
  | refl x => exact ⟨[],rfl,.nil x⟩
  | step e _ ih =>
    obtain ⟨xs,h,p⟩ := ih
    exact ⟨_::xs, by simp [h], .cons e p⟩

theorem Trace.steps {x y : BinTree} {xs : List BinTree} (h : Trace x xs y) :
    RotSteps xs.length x y := by
  induction h with
  | nil x => exact .refl x
  | cons e _ ih => exact .step e ih

section
variable [DecidableEq BinTree]

/-- Number of edges on this particular path that collapse after the given projection. -/
def hits (f : BinTree → BinTree) : BinTree → List BinTree → ℕ
  | _, [] => 0
  | x, y::ys => hits f y ys + if f x = f y then 1 else 0

/-- Apply a projection and drop precisely the edges that collapse. -/
def compress (p : BinTree → BinTree) : BinTree → List BinTree → List BinTree
  | _, [] => []
  | x, y::ys => if p x = p y then compress p y ys else p y :: compress p y ys

theorem Trace.counted {x y : BinTree} {xs : List BinTree} (p : Trace x xs y)
    (f : BinTree → BinTree) : Counted f xs.length (hits f x xs) x y := by
  induction p with
  | nil x => exact .refl x
  | @cons x y z ys e _ ih =>
    by_cases he : f x = f y
    · simpa [hits,he] using Counted.collapsed e he ih
    · simpa [hits,he] using Counted.retained e he ih

theorem Trace.project {x y : BinTree} {xs : List BinTree} (w : Trace x xs y)
    (p : BinTree → BinTree) (hp : ∀ {a b}, RotStep a b → p a = p b ∨ RotStep (p a) (p b)) :
    Trace (p x) (compress p x xs) (p y) := by
  induction w with
  | nil x => exact .nil _
  | @cons x y z ys e _ ih =>
    by_cases he : p x = p y
    · simpa [compress,he] using ih
    · simpa [compress,he] using Trace.cons ((hp e).resolve_left he) ih

theorem Trace.hits_le {x z : BinTree} {xs : List BinTree} (w : Trace x xs z)
    (p v u : BinTree → BinTree) (n : ℕ) (hx : leaves x = n)
    (hs : ∀ {a b}, RotStep a b → leaves a = n → p a ≠ p b → v (p a) = v (p b) → u a = u b) :
    hits v (p x) (compress p x xs) ≤ hits u x xs := by
  induction w with
  | nil => exact le_rfl
  | @cons x y z ys e _ ih =>
    have tail := ih ((step_leaves e).symm.trans hx)
    by_cases he : p x = p y
    · simp only [compress,he,if_pos,hits]
      exact tail.trans (Nat.le_add_right ..)
    · simp only [compress,he,if_false,hits]
      by_cases hv : v (p x) = v (p y)
      · simpa [hv,hs e hx he hv] using tail
      · simp only [hv,if_false,Nat.add_zero]
        exact tail.trans (Nat.le_add_right ..)

/-- The same compressed trace works for all deletion masks. -/
theorem transfer_hits (k v u : Mask) {x y : BinTree} {xs : List BinTree} (w : Trace x xs y)
    (hc : Separates k u 0 (leaves x))
    (hm : ∀ i, i < leaves x → k i = true → v (rank k i) = u i) :
    hits (keepLeaves v) (keepLeaves k x) (compress (keepLeaves k) x xs) ≤
      hits (keepLeaves u) x xs := by
  apply w.hits_le _ _ _ (leaves x) rfl
  intro a b e ha hk hv
  have hb := (step_leaves e).symm.trans ha
  rw [keep_compose_of_rank k v u a (by simpa only [ha] using hm),
    keep_compose_of_rank k v u b (by simpa only [hb] using hm)] at hv
  exact collapse_transfer k u e (by simpa only [ha] using hc) hk hv

theorem Trace.deletion {x y : BinTree} {xs : List BinTree} (w : Trace x xs y) (u : Mask) :
    rotDist (keepLeaves u x) (keepLeaves u y) + hits (keepLeaves u) x xs ≤ xs.length :=
  deletion_bound _ (w.counted _)

end
end A005152Transfer

end

section

namespace A005152Bridge

open OMA.S_oeis_a005152

theorem step_symm {t u : BinTree} (h : RotStep t u) : RotStep u t := by
  induction h with
  | rotRight a b c => exact .rotLeft a b c
  | rotLeft a b c => exact .rotRight a b c
  | inLeft _ ih => exact .inLeft ih
  | inRight _ ih => exact .inRight ih

theorem steps_trans {t u v : BinTree} {k m : ℕ} (h : RotSteps k t u) (g : RotSteps m u v) :
    RotSteps (k + m) t v := by
  induction h with
  | refl => simpa using g
  | step h _ ih => simpa [Nat.succ_add] using RotSteps.step h (ih g)

theorem steps_symm {t u : BinTree} {k : ℕ} (h : RotSteps k t u) : RotSteps k u t := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact steps_trans ih (.step (step_symm h) (.refl _))

theorem steps_in_left {t u : BinTree} {k : ℕ} (h : RotSteps k t u) (r : BinTree) :
    RotSteps k (.node t r) (.node u r) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.inLeft h) ih

theorem steps_in_right {t u : BinTree} {k : ℕ} (h : RotSteps k t u) (l : BinTree) :
    RotSteps k (.node l t) (.node l u) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.inRight h) ih

def comb : ℕ → BinTree
  | 0 => .leaf
  | n + 1 => .node .leaf (comb n)

theorem join_combs (a b : ℕ) :
    RotSteps a (.node (comb a) (comb b)) (comb (a + b + 1)) := by
  induction a with
  | zero => simpa [comb] using RotSteps.refl (.node .leaf (comb b))
  | succ a ih =>
    simpa [comb, Nat.succ_add] using
      RotSteps.step (.rotRight .leaf (comb a) (comb b)) (steps_in_right ih .leaf)

theorem reaches_comb (t : BinTree) : ∃ k, RotSteps k t (comb t.size) := by
  induction t with
  | leaf => exact ⟨0, .refl _⟩
  | node l r ihl ihr =>
    obtain ⟨k, hl⟩ := ihl
    obtain ⟨m, hr⟩ := ihr
    have sz : (BinTree.node l r).size = l.size + r.size + 1 := by
      change 1 + l.size + r.size = l.size + r.size + 1
      omega
    rw [sz]
    exact ⟨_, steps_trans (steps_trans (steps_in_left hl r) (steps_in_right hr (comb l.size)))
      (join_combs l.size r.size)⟩

theorem connected {t u : BinTree} (h : t.size = u.size) : ∃ k, RotSteps k t u := by
  obtain ⟨k, ht⟩ := reaches_comb t
  obtain ⟨m, hu⟩ := reaches_comb u
  rw [h] at ht
  exact ⟨_, steps_trans ht (steps_symm hu)⟩

theorem rotDist_le_of_steps {t u : BinTree} {k : ℕ} (h : RotSteps k t u) : rotDist t u ≤ k :=
  Nat.sInf_le (s := {j | RotSteps j t u}) h

theorem rotDist_realized {t u : BinTree} (h : t.size = u.size) :
    RotSteps (rotDist t u) t u :=
  Nat.sInf_mem (s := {k | RotSteps k t u}) (connected h)

theorem le_rotDist_of_paths {t u : BinTree} {D : ℕ} (hsize : t.size = u.size)
    (h : ∀ k, RotSteps k t u → D ≤ k) : D ≤ rotDist t u :=
  h _ (rotDist_realized hsize)

theorem maxRotDist_eq_of_bounds {n D : ℕ}
    (hu : ∀ t u : BinTree, t.size = n → u.size = n → rotDist t u ≤ D)
    (hl : ∃ t u : BinTree, t.size = n ∧ u.size = n ∧ D ≤ rotDist t u) :
    maxRotDist n = D := by
  obtain ⟨t, u, ht, hu', hl'⟩ := hl
  let S : Set ℕ := {d | ∃ a b : BinTree, a.size = n ∧ b.size = n ∧ rotDist a b = d}
  change sSup S = D
  have hm : rotDist t u ∈ S := ⟨t, u, ht, hu', rfl⟩
  have hb : ∀ d ∈ S, d ≤ D := by
    rintro d ⟨a, b, ha, hb, rfl⟩
    exact hu a b ha hb
  exact le_antisymm (csSup_le ⟨_, hm⟩ hb) (hl'.trans (le_csSup ⟨D, hb⟩ hm))

theorem maxRotDist_eq_of_paths {n D : ℕ}
    (hu : ∀ t u : BinTree, t.size = n → u.size = n → ∃ k ≤ D, RotSteps k t u)
    (hl : ∃ t u : BinTree, t.size = n ∧ u.size = n ∧ ∀ k, RotSteps k t u → D ≤ k) :
    maxRotDist n = D := by
  apply maxRotDist_eq_of_bounds
  · intro t u ht hu'
    obtain ⟨k, hk, hstep⟩ := hu t u ht hu'
    exact (rotDist_le_of_steps hstep).trans hk
  · obtain ⟨t, u, ht, hu', hl'⟩ := hl
    exact ⟨t, u, ht, hu', le_rotDist_of_paths (ht.trans hu'.symm) hl'⟩

end A005152Bridge

end

section

namespace PourninFamily.Edge

open OMA.S_oeis_a005152

/-- Read the same unrooted plane tree from its first leaf; the accumulator is the far branch. -/
def rerootAux : BinTree → BinTree → BinTree
  | .leaf, acc => acc
  | .node l r, acc => rerootAux l (.node r acc)

def reroot (t : BinTree) : BinTree := rerootAux t .leaf

theorem rerootAux_fringe (x : BinTree) {u v : BinTree} (e : RotStep u v) :
    RotStep (rerootAux x u) (rerootAux x v) := by
  induction x generalizing u v with
  | leaf => exact e
  | node l r hl _ => exact hl (.inRight e)

theorem rerootAux_step {x y : BinTree} (e : RotStep x y) (acc : BinTree) :
    RotStep (rerootAux x acc) (rerootAux y acc) := by
  induction e generalizing acc with
  | rotRight a b c => exact rerootAux_fringe a (.rotLeft b c acc)
  | rotLeft a b c => exact rerootAux_fringe a (.rotRight b c acc)
  | inLeft e ih => exact ih _
  | inRight e _ => exact rerootAux_fringe _ (.inLeft e)

theorem reroot_steps {x y : BinTree} {k : ℕ} (h : RotSteps k x y) :
    RotSteps k (reroot x) (reroot y) := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (rerootAux_step e _) ih

end PourninFamily.Edge

end

section

namespace A005152Gap

open OMA.S_oeis_a005152 A005152Lower A005152Transfer A005152Weighted A005152Bridge

theorem accumulated {x y : BinTree} {xs : List BinTree} (p : Trace x xs y)
    (f : BinTree → ℕ) (d w : BinTree → BinTree) (v : ℕ)
    (hs : ∀ {u t}, RotStep u t → f u ≤ hit d u t + v * hit w u t + f t) :
    f x ≤ hits d x xs + v * hits w x xs + f y := by
  induction p with
  | nil => simp [hits]
  | @cons u t z ts e _ ih =>
    have h := hs e
    simp only [hits, Nat.mul_add]
    unfold hit at h
    omega

/-- Transfer a locally certified flip-deletion cost to a path of unrestricted trees. -/
theorem traced_bound (k d w dl wl : Mask) (v bound : ℕ) {x y : BinTree}
    {xs : List BinTree} (p : Trace x xs y)
    (hd : Separates k d 0 (leaves x))
    (hrd : ∀ i, i < leaves x → k i = true → dl (rank k i) = d i)
    (hw : Separates k w 0 (leaves x))
    (hrw : ∀ i, i < leaves x → k i = true → wl (rank k i) = w i)
    (pot : ∃ f : BinTree → ℕ,
      (∀ {a b}, RotStep a b →
        f a ≤ hit (keepLeaves dl) a b + v * hit (keepLeaves wl) a b + f b) ∧
      bound + f (keepLeaves k y) ≤ f (keepLeaves k x)) :
    rotDist (keepLeaves d x) (keepLeaves d y) + bound ≤ xs.length + v * hits (keepLeaves w) x xs := by
  obtain ⟨f, hf, ends⟩ := pot
  have localPath := p.project (keepLeaves k) (keepLeaves_step k)
  have cost := accumulated localPath f (keepLeaves dl) (keepLeaves wl) v hf
  have dBound := transfer_hits k dl d p hd hrd
  have wBound := Nat.mul_le_mul_left v (transfer_hits k wl w p hw hrw)
  have drops := p.deletion d
  omega

/-- The minimum-length path, with a bound on its monitored flips, obeys the same estimate. -/
theorem distance_bound (k d w dl wl : Mask) (v bound cap : ℕ) {x y : BinTree}
    (hsz : x.size = y.size)
    (hd : Separates k d 0 (leaves x))
    (hrd : ∀ i, i < leaves x → k i = true → dl (rank k i) = d i)
    (hw : Separates k w 0 (leaves x))
    (hrw : ∀ i, i < leaves x → k i = true → wl (rank k i) = w i)
    (watch : v = 0 ∨ ∀ c, Counted (keepLeaves w) (rotDist x y) c x y → c ≤ cap)
    (pot : ∃ f : BinTree → ℕ,
      (∀ {a b}, RotStep a b →
        f a ≤ hit (keepLeaves dl) a b + v * hit (keepLeaves wl) a b + f b) ∧
      bound + f (keepLeaves k y) ≤ f (keepLeaves k x)) :
    rotDist (keepLeaves d x) (keepLeaves d y) + bound ≤ rotDist x y + v * cap := by
  obtain ⟨xs, hl, p⟩ := trace_of_steps (rotDist_realized hsz)
  have h := traced_bound k d w dl wl v bound p hd hrd hw hrw pot
  rw [hl] at h
  rcases watch with rfl | watch
  · simpa using h
  · have hc := p.counted (keepLeaves w)
    rw [hl] at hc
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (watch _ hc)) _)

theorem reroot_distance {x y : BinTree} (hsz : x.size = y.size) :
    rotDist (PourninFamily.Edge.reroot x) (PourninFamily.Edge.reroot y) ≤ rotDist x y :=
  rotDist_le_of_steps (PourninFamily.Edge.reroot_steps (rotDist_realized hsz))

end A005152Gap

end

section

namespace A005152Masks

def screenB (k i : ℕ) : Bool := decide (i < 4 ∨ i = k + 6 ∨ i = k + 7)
def screenC (k i : ℕ) : Bool := decide (i < 3 ∨ i = k + 7)
def endB (q i : ℕ) : Bool := decide (i < 3 ∨ (q - 5 ≤ i ∧ i < q - 1))
def endC (q i : ℕ) : Bool := decide ((1 ≤ i ∧ i ≤ 3) ∨ (q - 5 ≤ i ∧ i < q - 1))

end A005152Masks

end

section

namespace PourninFamily

open OMA.S_oeis_a005152

inductive Direction | left | right

/-- Internal nodes in a spine are listed from the root; the final child is a leaf. -/
def spine : List Direction → BinTree
  | [] => .leaf
  | .left :: ds => .node (spine ds) .leaf
  | .right :: ds => .node .leaf (spine ds)

private def left (t : BinTree) : BinTree := .node t .leaf
private def right (t : BinTree) : BinTree := .node .leaf t

def plusTail : ℕ → BinTree
  | 0 => spine [.right, .right]
  | 1 => spine [.right, .right, .right]
  | k + 2 => left (right (plusTail k))

def minusTail : ℕ → BinTree
  | 0 => spine [.left, .right]
  | 1 => spine [.left, .left, .right]
  | k + 2 => right (left (minusTail k))

/-- The plus tree in the polygon on `k+7` vertices, rooted at `{0,k+6}`. -/
def plus (k : ℕ) : BinTree :=
  .node (spine [.right, .right]) (plusTail k)

/-- The minus tree in the polygon on `k+7` vertices, rooted at `{0,k+6}`. -/
def minus : ℕ → BinTree
  | 0 => spine [.left, .right, .right, .left, .right]
  | 1 => spine [.left, .right, .right, .left, .left, .right]
  | 2 => .node (spine [.right, .right, .left, .left, .right]) (spine [.right])
  | 3 => .node (spine [.right, .left, .right, .left, .left, .right]) (spine [.right])
  | 4 => .node (spine [.right, .left, .right, .left, .left, .right]) (spine [.left, .right])
  | k + 5 => .node (spine [.left, .right, .left, .right, .left, .left, .right]) (minusTail k)

private theorem size_spine : ∀ ds, (spine ds).size = ds.length
  | [] => rfl
  | .left :: ds => by simp [spine, BinTree.size, size_spine ds, Nat.add_comm]
  | .right :: ds => by simp [spine, BinTree.size, size_spine ds, Nat.add_comm]

private theorem size_plusTail : ∀ k, (plusTail k).size = k + 2
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp only [plusTail, left, right, BinTree.size, size_plusTail k]; omega

theorem size_minusTail : ∀ k, (minusTail k).size = k + 2
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp only [minusTail, left, right, BinTree.size, size_minusTail k]; omega

theorem size_plus (k : ℕ) : (plus k).size = k + 5 := by
  simp [plus, BinTree.size, size_spine, size_plusTail]
  omega

theorem size_minus : ∀ k, (minus k).size = k + 5
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | k + 5 => by simp [minus, BinTree.size, size_spine, size_minusTail]; omega

end PourninFamily

end

section

/-! The same Pournin pair rooted at the edge `{2,3}`. This choice turns deletion
of polygon vertex 1 into pruning the rightmost leaf. Reflection in Proposition 3
fixes the root edge and exchanges its ends. -/

namespace PourninFamily.Edge

open OMA.S_oeis_a005152

def left (t : BinTree) : BinTree := .node t .leaf
def right (t : BinTree) : BinTree := .node .leaf t

def mirror : BinTree → BinTree
  | .leaf => .leaf
  | .node a b => .node (mirror b) (mirror a)

@[simp] theorem mirror_twice (t : BinTree) : mirror (mirror t) = t := by
  induction t with
  | leaf => rfl
  | node _ _ hl hr => simp [mirror, hl, hr]

@[simp] theorem size_mirror (t : BinTree) : (mirror t).size = t.size := by
  induction t with
  | leaf => rfl
  | node _ _ hl hr => simp only [mirror, BinTree.size, hl, hr]; omega

def dropRight : BinTree → BinTree
  | .leaf => .leaf
  | .node l .leaf => l
  | .node l (.node a b) => .node l (dropRight (.node a b))

/-- The minus tree on an `(k+7)`-gon, with leaves starting at the side `{3,4}`. -/
def minus : ℕ → BinTree
  | 0 => spine [.right, .right, .left, .left, .right]
  | k + 1 => right (right (right (left (minusTail k))))

/-- The plus tree on the same rooted polygon. -/
def plus : ℕ → BinTree
  | 0 => spine [.left, .left, .left, .right, .right]
  | k + 1 => left (mirror (minus k))

theorem size_minus : ∀ k, (minus k).size = k+5
  | 0 => rfl
  | k+1 => by simp only [minus, left, right, BinTree.size, size_minusTail]; omega

theorem size_plus : ∀ k, (plus k).size = k+5
  | 0 => rfl
  | k+1 => by simp only [plus, left, BinTree.size, size_mirror, size_minus]; omega

theorem drop_plus (k : ℕ) : dropRight (plus (k+1)) = mirror (minus k) := rfl

theorem drop_minus : ∀ k, dropRight (minus (k+1)) = mirror (plus k)
  | 0 => rfl
  | 1 => rfl
  | k+2 => by
    change right (right (right (right (left (minusTail k))))) =
      right (mirror (mirror (minus (k+1))))
    rw [mirror_twice]
    rfl

theorem mirror_step {a b : BinTree} (h : RotStep a b) : RotStep (mirror a) (mirror b) := by
  induction h with
  | rotRight a b c => exact .rotLeft (mirror c) (mirror b) (mirror a)
  | rotLeft a b c => exact .rotRight (mirror c) (mirror b) (mirror a)
  | inLeft _ ih => exact .inRight ih
  | inRight _ ih => exact .inLeft ih

theorem mirror_steps {k : ℕ} {a b : BinTree} (h : RotSteps k a b) :
    RotSteps k (mirror a) (mirror b) := by
  induction h with
  | refl t => exact .refl _
  | step h _ ih => exact .step (mirror_step h) ih

theorem distance_mirror (a b : BinTree) : rotDist (mirror a) (mirror b) = rotDist a b := by
  apply congrArg sInf
  ext k
  change RotSteps k (mirror a) (mirror b) ↔ RotSteps k a b
  exact ⟨fun h => by simpa using mirror_steps h, mirror_steps⟩

theorem distance_after_deletion (k : ℕ) :
    rotDist (dropRight (minus (k+1))) (dropRight (plus (k+1))) = rotDist (plus k) (minus k) := by
  rw [drop_minus, drop_plus, distance_mirror]

theorem dropRight_step {x y : BinTree} (h : RotStep x y) :
    dropRight x = dropRight y ∨ RotStep (dropRight x) (dropRight y) := by
  induction h with
  | rotRight a b c =>
    cases c with
    | leaf => exact .inl rfl
    | node _ _ => exact .inr (.rotRight ..)
  | rotLeft a b c =>
    cases c with
    | leaf => exact .inl rfl
    | node _ _ => exact .inr (.rotLeft ..)
  | @inLeft l l' r h _ =>
    cases r with
    | leaf => exact .inr h
    | node _ _ => exact .inr (.inLeft h)
  | @inRight l r r' h ih =>
    cases r <;> cases r'
    · cases h
    · cases h
    · cases h
    · rcases ih with he | hs
      · exact .inl (congrArg (BinTree.node l) he)
      · exact .inr (.inRight hs)

end PourninFamily.Edge

end

section

namespace PourninFamily.Edge

open OMA.S_oeis_a005152

def dropLeft : BinTree → BinTree
  | .leaf => .leaf
  | .node .leaf r => r
  | .node (.node a b) r => .node (dropLeft (.node a b)) r

theorem drop_both_minus : ∀ k, dropRight (dropLeft (minus (k+2))) = minus k
  | 0 => rfl
  | _k+1 => rfl

theorem drop_both_plus : ∀ k, dropRight (dropLeft (plus (k+2))) = plus k
  | 0 => rfl
  | 1 => rfl
  | _k+2 => rfl

theorem dropLeft_eq (t : BinTree) : dropLeft t = mirror (dropRight (mirror t)) := by
  induction t with
  | leaf => rfl
  | node l r hl _ =>
    cases l with
    | leaf => simp only [dropLeft, mirror, dropRight, mirror_twice]
    | node a b =>
      change BinTree.node (dropLeft (.node a b)) r =
        BinTree.node (mirror (dropRight (mirror (.node a b)))) (mirror (mirror r))
      rw [← hl, mirror_twice]

theorem dropLeft_step {x y : BinTree} (h : RotStep x y) :
    dropLeft x = dropLeft y ∨ RotStep (dropLeft x) (dropLeft y) := by
  rw [dropLeft_eq, dropLeft_eq]
  rcases dropRight_step (mirror_step h) with eq | step
  · exact .inl (congrArg mirror eq)
  · exact .inr (mirror_step step)

/-- Width of the sibling of the rightmost leaf. The width identifies the
third polygon vertex of the triangle incident to the corresponding side. -/
def rightLink : BinTree → ℕ
  | .leaf => 0
  | .node l .leaf => l.size + 1
  | .node _ (.node a b) => rightLink (.node a b)

private theorem same_size {x y : BinTree} (h : RotStep x y) : x.size = y.size := by
  induction h <;> simp_all [BinTree.size] <;> omega

theorem rightLink_step {x y : BinTree} (h : RotStep x y) :
    rightLink x = rightLink y ∨ dropRight x = dropRight y := by
  induction h with
  | rotRight a b c => cases c <;> first | exact .inr rfl | exact .inl rfl
  | rotLeft a b c => cases c <;> first | exact .inr rfl | exact .inl rfl
  | @inLeft l l' r h _ =>
    cases r with
    | leaf => exact .inl (congrArg (· + 1) (same_size h))
    | node _ _ => exact .inl rfl
  | @inRight l r r' h ih =>
    cases r <;> cases r'
    · cases h
    · cases h
    · cases h
    · rcases ih with hl | hd
      · exact .inl hl
      · exact .inr (congrArg (BinTree.node l) hd)

theorem projected_with_link {n : ℕ} {x y : BinTree} (h : RotSteps n x y) :
    ∃ j, RotSteps j (dropRight x) (dropRight y) ∧
      j + (if rightLink x = rightLink y then 0 else 1) ≤ n := by
  induction h with
  | refl => exact ⟨0, .refl _, by simp⟩
  | @step n x z y hs _ ih =>
    obtain ⟨j, hj, hb⟩ := ih
    by_cases he : dropRight x = dropRight z
    · refine ⟨j, he ▸ hj, ?_⟩
      split <;> split at hb <;> omega
    · have hlink := (rightLink_step hs).resolve_right he
      refine ⟨j+1, .step ((dropRight_step hs).resolve_left he) hj, ?_⟩
      rw [hlink]
      split <;> split at hb <;> omega

theorem rightLink_left_minus (k : ℕ) : rightLink (dropLeft (minus (k+2))) = k+4 := by
  change (minusTail (k+1)).size + 1 = k+4
  rw [size_minusTail]

theorem rightLink_left_plus (k : ℕ) : rightLink (dropLeft (plus (k+2))) = k+6 := by
  change (left (left (left (mirror (minusTail k))))).size + 1 = k+6
  simp only [left, BinTree.size, size_mirror, size_minusTail]
  omega

/-- After deleting vertex 3, deleting vertex 1 saves at least one further
rotation on every path, exactly the second stage of Pournin's Theorem 7. -/
theorem second_deletion_lower (k : ℕ) {j : ℕ}
    (path : RotSteps j (dropLeft (minus (k+2))) (dropLeft (plus (k+2)))) :
    rotDist (minus k) (plus k) + 1 ≤ j := by
  obtain ⟨s, hs, hb⟩ := projected_with_link path
  rw [drop_both_minus, drop_both_plus] at hs
  rw [rightLink_left_minus, rightLink_left_plus, if_neg (by omega)] at hb
  exact Nat.le_trans (Nat.add_le_add_right (Nat.sInf_le hs) 1) hb

end PourninFamily.Edge

end

section

namespace A005152Masks
open A005152Transfer A005152Lower OMA.S_oeis_a005152

def Compatible (k v u : Mask) (len : ℕ) : Prop :=
  Separates k u 0 len ∧ ∀ i, i < len → k i = true → v (rank k i) = u i

def deleteB (i : ℕ) : Bool := decide (i ≠ 1 ∧ i ≠ 2)
def deleteC (i : ℕ) : Bool := decide (i ≠ 1)
def watch (i : ℕ) : Bool := decide (i ≠ 0)
def four (i : ℕ) : Bool := decide (i < 4)
def cutEnd (q i : ℕ) : Bool := decide (i < q-4)

/-- Keeping the two cells on every transition of `u` suffices for all intervals. -/
theorem separates_of_guards {k u : Mask} {lo hi : ℕ}
    (guard : ∀ i, lo ≤ i → i+1 < hi → u i ≠ u (i+1) → k i = true ∧ k (i+1) = true) :
    Separates k u lo hi := by
  intro s len hs he hk hu
  by_contra missing
  have adj : ∀ i, s ≤ i → i+1 < s+len → u i = u (i+1) := by
    intro i hlow hhi
    by_contra hn
    obtain ⟨ki,ki'⟩ := guard i (by omega) (by omega) hn
    cases ui : u i with
    | true => exact missing ⟨i,hlow,by omega,by simp [both,ki,ui]⟩
    | false =>
      have hj : u (i+1) = true := by cases hv : u (i+1) <;> simp_all
      exact missing ⟨i+1,by omega,hhi,by simp [both,ki',hj]⟩
  have eqbase : ∀ i, s ≤ i → i < s+len → u i = u s := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rfl
    | succ i hi ih => intro ht; exact (adj i hi ht).symm.trans (ih (by omega))
  obtain ⟨i,hil,hih,hki⟩ := hk
  obtain ⟨j,hjl,hjh,huj⟩ := hu
  have hui := (eqbase i hil hih).trans ((eqbase j hjl hjh).symm.trans huj)
  exact missing ⟨i,hil,hih,by simp [both,hki,hui]⟩

private theorem rank_mono (m : Mask) : Monotone (rank m) := Nat.count_monotone _

private theorem rank_prefix {m : Mask} {b : ℕ} (h : ∀ j < b, m j = true) : rank m b = b := by
  unfold rank
  rw [Nat.count_eq_card_filter_range]
  have eq : (Finset.range b).filter (fun j => m j = true) = Finset.range b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    exact h j
  rw [eq, Finset.card_range]

private theorem rank_prefix_mask {m v : Mask} {p : ℕ}
    (hpre : ∀ j < p, m j = true) (htail : ∀ j, p ≤ j → v j = true) (i : ℕ) :
    v (rank m i) = v i := by
  by_cases hi : i ≤ p
  · rw [rank_prefix (by intro j hj; exact hpre j (by omega))]
  · have hmon := rank_mono m (show p ≤ i by omega)
    rw [rank_prefix hpre] at hmon
    rw [htail _ hmon, htail _ (by omega)]

theorem compatible_B (k : ℕ) : Compatible (screenB k) deleteB deleteB (k+11) := by
  constructor
  · apply separates_of_guards
    intro i _ _ h
    simp only [deleteB,screenB,decide_eq_true_eq,ne_eq,decide_eq_decide] at *
    omega
  · intro i _ _
    exact rank_prefix_mask (p:=3) (by intro j hj; simp [screenB]; omega)
      (by intro j hj; simp [deleteB]; omega) i

theorem compatible_C (k : ℕ) : Compatible (screenC k) deleteC deleteC (k+11) := by
  constructor
  · apply separates_of_guards
    intro i _ _ h
    simp only [deleteC,screenC,decide_eq_true_eq,ne_eq,decide_eq_decide] at *
    omega
  · intro i _ _
    exact rank_prefix_mask (p:=2) (by intro j hj; simp [screenC]; omega)
      (by intro j hj; simp [deleteC]; omega) i

theorem compatible_watchB (k : ℕ) : Compatible (screenB k) watch watch (k+11) := by
  constructor
  · apply separates_of_guards
    intro i _ _ h
    simp only [watch,screenB,decide_eq_true_eq,ne_eq,decide_eq_decide] at *
    omega
  · intro i _ _
    exact rank_prefix_mask (p:=1) (by intro j hj; simp [screenB]; omega)
      (by intro j hj; simp [watch]; omega) i

theorem compatible_watchC (k : ℕ) : Compatible (screenC k) watch watch (k+11) := by
  constructor
  · apply separates_of_guards
    intro i _ _ h
    simp only [watch,screenC,decide_eq_true_eq,ne_eq,decide_eq_decide] at *
    omega
  · intro i _ _
    exact rank_prefix_mask (p:=1) (by intro j hj; simp [screenC]; omega)
      (by intro j hj; simp [watch]; omega) i

private theorem cut_rank {k : Mask} {q : ℕ} (hq : 9 ≤ q)
    (h3 : rank k (q-5) = 3) (hkeep : k (q-5) = true) (i : ℕ) :
    four (rank k i) = cutEnd q i := by
  have rs : rank k ((q-5)+1) = rank k (q-5)+1 := by simp [rank, Nat.count_succ, hkeep]
  have h4 : rank k (q-4) = 4 := by rwa [show (q-5)+1=q-4 by omega, h3] at rs
  by_cases h : i < q-4
  · have hm := rank_mono k (show i ≤ q-5 by omega)
    simp only [h3] at hm
    simp [four, cutEnd, h, show rank k i < 4 by omega]
  · have hm := rank_mono k (show q-4 ≤ i by omega)
    simp only [h4] at hm
    simp [four, cutEnd, h, show ¬ rank k i < 4 by omega]

theorem compatible_endB (q : ℕ) (hq : 9 ≤ q) : Compatible (endB q) four (cutEnd q) (q-1) := by
  constructor
  · apply separates_of_guards
    intro i _ _ h
    simp only [cutEnd,endB,decide_eq_true_eq,ne_eq,decide_eq_decide] at *
    omega
  · intro i _ _
    apply cut_rank hq _ (by simp [endB]; omega)
    unfold rank
    rw [Nat.count_eq_card_filter_range]
    have e : (Finset.range (q-5)).filter (fun i => endB q i = true) = {0,1,2} := by
      ext j; simp [endB]; omega
    rw [e]; decide

theorem compatible_endC (q : ℕ) (hq : 9 ≤ q) : Compatible (endC q) four (cutEnd q) (q-1) := by
  constructor
  · apply separates_of_guards
    intro i _ _ h
    simp only [cutEnd,endC,decide_eq_true_eq,ne_eq,decide_eq_decide] at *
    omega
  · intro i _ _
    apply cut_rank hq _ (by simp [endC]; omega)
    unfold rank
    rw [Nat.count_eq_card_filter_range]
    have e : (Finset.range (q-5)).filter (fun i => endC q i = true) = {1,2,3} := by
      ext j; simp [endC]; omega
    rw [e]; decide

end A005152Masks

namespace A005152Masks
open A005152Transfer A005152Lower OMA.S_oeis_a005152 PourninFamily.Edge

private theorem pos_leaves (t : BinTree) : 0 < leaves t := by rw [leaves_eq_size_succ]; omega

private theorem restrict_all (m : Mask) (t : BinTree) (o : ℕ)
    (h : ∀ i, o ≤ i → i < o+leaves t → m i=true) : restrict m t o = some t := by
  induction t generalizing o with
  | leaf => simp [restrict, h o le_rfl (by simp [leaves])]
  | node l r il ir =>
    simp only [leaves] at h
    rw [restrict,il o (by intro i hi hj; exact h i hi (by omega)),
      ir _ (by intro i hi hj; exact h i (by omega) (by omega))]
    rfl

private def droppedLeft : BinTree → Option BinTree
  | .leaf => none
  | .node l r => some (dropLeft (.node l r))

private theorem restrict_dropLeft (t : BinTree) : restrict watch t 0 = droppedLeft t := by
  induction t with
  | leaf => rfl
  | node l r il _ =>
    rw [restrict,il,restrict_all watch r _ (by intro i hi _; simp [watch]; have := pos_leaves l; omega)]
    cases l <;> rfl

theorem keep_dropLeft (t : BinTree) : keepLeaves watch t = dropLeft t := by
  unfold keepLeaves
  rw [restrict_dropLeft]; cases t <;> rfl

def first (n i : ℕ) : Bool := decide (i<n)

private def droppedRight : BinTree → Option BinTree
  | .leaf => none
  | .node l r => some (dropRight (.node l r))

private theorem restrict_dropRight (t : BinTree) (o : ℕ) :
    restrict (first (o+leaves t-1)) t o = droppedRight t := by
  induction t generalizing o with
  | leaf => simp [first,restrict,leaves,droppedRight]
  | node l r _ ir =>
    have positive := pos_leaves r
    have cut : o + leaves (.node l r)-1 = (o+leaves l)+leaves r-1 := by simp [leaves,Nat.add_assoc]
    rw [cut,restrict,restrict_all _ l o (by intro i _ hi; simp [first]; omega),ir]
    cases r <;> rfl

theorem keep_dropRight (t : BinTree) : keepLeaves (first (leaves t-1)) t = dropRight t := by
  have h := restrict_dropRight t 0
  simp only [Nat.zero_add] at h
  unfold keepLeaves
  rw [h]; cases t <;> rfl

private theorem leaves_dropRight (t : BinTree) : leaves (dropRight t) = max 1 (leaves t-1) := by
  induction t with
  | leaf => rfl
  | node l r _ ir =>
    cases r with
    | leaf => simp only [dropRight,leaves]; have := pos_leaves l; omega
    | node a b =>
      change leaves l + leaves (dropRight (.node a b)) = _
      rw [ir]
      simp only [leaves]
      have := pos_leaves a
      have := pos_leaves b
      omega

private theorem rank_first (n i : ℕ) : rank (first n) i = min i n := by
  unfold rank
  rw [Nat.count_eq_card_filter_range]
  have e : (Finset.range i).filter (fun j => first n j = true) = Finset.range (min i n) := by
    ext j; simp [first]
  rw [e, Finset.card_range]

private theorem keep_first_first {a b : ℕ} (h : a ≤ b) (t : BinTree) :
    keepLeaves (first a) (keepLeaves (first b) t) = keepLeaves (first a) t := by
  rw [keep_compose]
  have e : pulled (first b) (first a) = first a := by
    funext i
    simp only [pulled, rank_first, first]
    by_cases hb : i < b
    · simp [hb,Nat.min_eq_left (Nat.le_of_lt hb)]
    · simp [hb,show ¬i<a by omega]
  rw [e]

theorem keep_dropRight3 (t : BinTree) (h : 4 ≤ leaves t) :
    keepLeaves (first (leaves t-3)) t = dropRight (dropRight (dropRight t)) := by
  have s1 : leaves (dropRight t) = leaves t - 1 := by rw [leaves_dropRight]; omega
  have s2 : leaves (dropRight (dropRight t)) = leaves t - 2 := by rw [leaves_dropRight,s1]; omega
  rw [← keep_dropRight (dropRight (dropRight t)), s2,
    ← keep_dropRight (dropRight t), s1, ← keep_dropRight t]
  rw [keep_first_first (by omega), keep_first_first (by omega)]
  congr 2

theorem keep_cutEnd_dropRight3 (q : ℕ) (t : BinTree) (hq : 5 ≤ q) (ht : leaves t=q-1) :
    keepLeaves (cutEnd q) t = dropRight (dropRight (dropRight t)) := by
  rw [← keep_dropRight3 t (by omega), ht]
  congr 1

end A005152Masks

end

section

namespace PourninFamily.Edge

open OMA.S_oeis_a005152

def cherry : BinTree := .node .leaf .leaf

/-- B and C on the `(k+7)`-gon, rooted at `{2,3}`. -/
def bMinus (k : ℕ) : BinTree := .node (right cherry) (minusTail k)
def cMinus (k : ℕ) : BinTree := .node (left cherry) (minusTail k)
def bPlus (k : ℕ) : BinTree := mirror (minus k)

def bFirst (k : ℕ) : BinTree := .node .leaf (.node cherry (left (minusTail k)))
def bSecond (k : ℕ) : BinTree := .node (right cherry) (left (minusTail k))
def cFirst (k : ℕ) : BinTree := .node cherry (.node .leaf (left (minusTail k)))
def cSecond (k : ℕ) : BinTree := .node (left cherry) (left (minusTail k))

/-- The B route removes `{2,5}`, then `{2,4}`, then `{2,6}`. -/
theorem b_first_step (k : ℕ) : RotStep (minus (k+1)) (bFirst k) :=
  .inRight (.rotLeft .leaf .leaf (left (minusTail k)))

theorem b_second_step (k : ℕ) : RotStep (bFirst k) (bSecond k) :=
  .rotLeft .leaf cherry (left (minusTail k))

theorem b_third_step (k : ℕ) : RotStep (bSecond k) (left (bMinus k)) :=
  .rotLeft (right cherry) (minusTail k) .leaf

/-- The C route interchanges the first two removed edges. -/
theorem c_first_step (k : ℕ) : RotStep (minus (k+1)) (cFirst k) :=
  .rotLeft .leaf .leaf (right (left (minusTail k)))

theorem c_second_step (k : ℕ) : RotStep (cFirst k) (cSecond k) :=
  .rotLeft cherry .leaf (left (minusTail k))

theorem c_third_step (k : ℕ) : RotStep (cSecond k) (left (cMinus k)) :=
  .rotLeft (left cherry) (minusTail k) .leaf

theorem prefix_B (k : ℕ) : RotSteps 3 (minus (k+1)) (left (bMinus k)) :=
  .step (b_first_step k) (.step (b_second_step k) (.step (b_third_step k) (.refl _)))

theorem prefix_C (k : ℕ) : RotSteps 3 (minus (k+1)) (left (cMinus k)) :=
  .step (c_first_step k) (.step (c_second_step k) (.step (c_third_step k) (.refl _)))

theorem b_second_collapses (k : ℕ) : dropLeft (bFirst k) = dropLeft (bSecond k) := rfl
theorem c_first_collapses (k : ℕ) : dropLeft (minus (k+1)) = dropLeft (cFirst k) := rfl

theorem b_first_retained (k : ℕ) : dropLeft (minus (k+1)) ≠ dropLeft (bFirst k) := by
  intro h
  cases h

theorem b_third_retained (k : ℕ) : dropLeft (bSecond k) ≠ dropLeft (left (bMinus k)) := by
  intro h
  cases h

theorem c_second_retained (k : ℕ) : dropLeft (cFirst k) ≠ dropLeft (cSecond k) := by
  intro h
  cases h

theorem c_third_retained (k : ℕ) : dropLeft (cSecond k) ≠ dropLeft (left (cMinus k)) := by
  intro h
  cases h

theorem plus_eq_common_ear (k : ℕ) : plus (k+1) = left (bPlus k) := rfl
theorem drop_bMinus (k : ℕ) : dropRight (left (bMinus k)) = bMinus k := rfl
theorem drop_cMinus (k : ℕ) : dropRight (left (cMinus k)) = cMinus k := rfl
theorem drop_bPlus (k : ℕ) : dropRight (plus (k+1)) = bPlus k := rfl

theorem b_to_c (k : ℕ) : RotStep (bMinus k) (cMinus k) :=
  .inLeft (.rotLeft .leaf .leaf .leaf)

theorem size_bMinus (k : ℕ) : (bMinus k).size = k+5 := by
  simp only [bMinus, right, cherry, BinTree.size, size_minusTail]; omega

theorem size_cMinus (k : ℕ) : (cMinus k).size = k+5 := by
  simp only [cMinus, left, cherry, BinTree.size, size_minusTail]; omega

theorem size_bPlus (k : ℕ) : (bPlus k).size = k+5 := by rw [bPlus, size_mirror, size_minus]

theorem common_ear_lower {x y : BinTree} {k : ℕ} (path : RotSteps k (left x) (left y)) :
    rotDist x y ≤ k := by
  obtain ⟨j, hj, hbound⟩ := projected_with_link path
  have hdist : rotDist x y ≤ j := Nat.sInf_le hj
  split at hbound <;> omega

end PourninFamily.Edge

end

section

namespace PourninFamily.Edge

open OMA.S_oeis_a005152 A005152Lower

def maskB (i : ℕ) : Bool := decide (i ≠ 1 ∧ i ≠ 2)
def maskC (i : ℕ) : Bool := decide (i ≠ 1)

theorem restrict_all_local (f : ℕ → Bool) (t : BinTree) (i : ℕ)
    (hall : ∀ j, i ≤ j → j < i+leaves t → f j = true) : restrict f t i = some t := by
  induction t generalizing i with
  | leaf => simp [restrict, hall i (le_refl _) (by simp [leaves])]
  | node a b h₁ h₂ =>
    simp only [leaves] at hall
    rw [restrict, h₁ _ (fun j h h' => hall _ h (by omega)),
      h₂ _ (fun j h h' => hall _ (by omega) (by omega))]
    rfl

theorem restrict_none_local (f : ℕ → Bool) (t : BinTree) (i : ℕ)
    (hall : ∀ j, i ≤ j → j < i+leaves t → f j = false) : restrict f t i = none := by
  induction t generalizing i with
  | leaf => simp [restrict, hall i (le_refl _) (by simp [leaves])]
  | node a b h₁ h₂ =>
    simp only [leaves] at hall
    rw [restrict, h₁ _ (fun j h h' => hall _ h (by omega)),
      h₂ _ (fun j h h' => hall _ (by omega) (by omega))]
    rfl

private theorem maskB_all (t : BinTree) {i : ℕ} (hi : 3 ≤ i) :
    restrict maskB t i = some t := restrict_all_local _ _ _ (by intro j h _; simp [maskB]; omega)

private theorem maskC_all (t : BinTree) {i : ℕ} (hi : 2 ≤ i) :
    restrict maskC t i = some t := restrict_all_local _ _ _ (by intro j h _; simp [maskC]; omega)

theorem bMinus_stage_first (k : ℕ) : keepLeaves maskB (bMinus (k+5)) = right (minusTail (k+5)) := by
  change keepLeaves maskB (.node (right cherry) (minusTail (k+5))) = _
  have htail : restrict maskB (minusTail (k+5)) 3 = some _ := maskB_all _ (by decide)
  simp [keepLeaves, right, cherry, restrict, leaves, maskB, join] at htail ⊢
  rw [htail]
  rfl

theorem cMinus_stage_first (k : ℕ) : keepLeaves maskC (cMinus (k+5)) = .node cherry (minusTail (k+5)) := by
  change keepLeaves maskC (.node (left cherry) (minusTail (k+5))) = _
  have htail : restrict maskC (minusTail (k+5)) 3 = some _ := maskC_all _ (by decide)
  simp [keepLeaves, left, cherry, restrict, leaves, maskC, join] at htail ⊢
  rw [htail]
  rfl

def stageBPlus (t : BinTree) : BinTree := left (left (left (right (left (left t)))))
def stageCPlus (t : BinTree) : BinTree := left (left (left (right (left (left (right t))))))

private theorem bPlus_expanded (k : ℕ) : bPlus (k+5) =
    left (left (left (right (left (right (left (right (mirror (minusTail k))))))))) := rfl

theorem bPlus_stage_first (k : ℕ) : keepLeaves maskB (bPlus (k+5)) = stageBPlus (mirror (minusTail k)) := by
  rw [bPlus_expanded]
  generalize mirror (minusTail k) = t
  have htail : restrict maskB t 3 = some t := maskB_all _ (by decide)
  have ht : 1 ≤ leaves t := by rw [leaves_eq_size_succ]; omega
  simp (disch := omega) [keepLeaves, left, right, stageBPlus, restrict, leaves, maskB, join,
    Nat.add_assoc] at htail ⊢
  rw [htail]
  split_ifs <;> first | rfl | omega

theorem cPlus_stage_first (k : ℕ) : keepLeaves maskC (bPlus (k+5)) = stageCPlus (mirror (minusTail k)) := by
  rw [bPlus_expanded]
  generalize mirror (minusTail k) = t
  have htail : restrict maskC t 3 = some t := maskC_all _ (by decide)
  have ht : 1 ≤ leaves t := by rw [leaves_eq_size_succ]; omega
  simp (disch := omega) [keepLeaves, left, right, stageCPlus, restrict, leaves, maskC, join,
    Nat.add_assoc] at htail ⊢
  rw [htail]
  split_ifs <;> first | rfl | omega

end PourninFamily.Edge

end

section

namespace PourninFamily.Edge

open OMA.S_oeis_a005152 A005152Lower

def afterThree (t : BinTree) : BinTree := dropRight (dropRight (dropRight (reroot t)))

theorem b_minus_projected (k : ℕ) :
    afterThree (keepLeaves maskB (bMinus (k+5))) = minus k := by
  rw [bMinus_stage_first]
  cases k <;> rfl

theorem c_minus_projected (k : ℕ) :
    afterThree (keepLeaves maskC (cMinus (k+5))) = mirror (plus (k+1)) := by
  rw [cMinus_stage_first]
  change _ = right (mirror (mirror (minus k)))
  rw [mirror_twice]
  cases k <;> rfl

theorem b_plus_projected (k : ℕ) :
    afterThree (keepLeaves maskB (bPlus (k+5))) = plus k := by
  rw [bPlus_stage_first]
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

theorem c_plus_projected (k : ℕ) :
    afterThree (keepLeaves maskC (bPlus (k+5))) = mirror (minus (k+1)) := by
  rw [cPlus_stage_first]
  rfl

end PourninFamily.Edge

end

section

/-! The common-fan upper bound of Daniel Sleator, Robert Tarjan, and William
Thurston, *Rotation Distance, Triangulations, and Hyperbolic Geometry*.
The polygon's vertices correspond to the internal inorder keys and the two
outer boundary positions. All paths below are constructed directly using the
registered tree rotations. -/

namespace OMA.S_oeis_a005152.Upper

open BinTree

theorem symmStep {x y : BinTree} (h : RotStep x y) : RotStep y x := by
  induction h with
  | rotRight a b c => exact .rotLeft a b c
  | rotLeft a b c => exact .rotRight a b c
  | inLeft _ ih => exact .inLeft ih
  | inRight _ ih => exact .inRight ih

theorem single {x y : BinTree} (h : RotStep x y) : RotSteps 1 x y := .step h (.refl _)

theorem appendSteps {i j : ℕ} {x y z : BinTree} (h : RotSteps i x y)
    (g : RotSteps j y z) : RotSteps (i+j) x z := by
  induction h with
  | refl _ => simpa using g
  | step e _ ih => simpa [Nat.add_right_comm] using RotSteps.step e (ih g)

theorem reverseSteps {i : ℕ} {x y : BinTree} (h : RotSteps i x y) : RotSteps i y x := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact appendSteps ih (single (symmStep e))

theorem liftLeft {i : ℕ} {x y : BinTree} (h : RotSteps i x y) (r : BinTree) :
    RotSteps i (.node x r) (.node y r) := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.inLeft e) ih

theorem liftRight {i : ℕ} {x y : BinTree} (h : RotSteps i x y) (l : BinTree) :
    RotSteps i (.node l x) (.node l y) := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.inRight e) ih

def rComb : ℕ → BinTree
  | 0 => .leaf
  | n + 1 => .node .leaf (rComb n)

def lComb : ℕ → BinTree
  | 0 => .leaf
  | n + 1 => .node (lComb n) .leaf

def rSpine : BinTree → ℕ
  | .leaf => 0
  | .node _ r => rSpine r + 1

def lSpine : BinTree → ℕ
  | .leaf => 0
  | .node l _ => lSpine l + 1

@[simp] theorem size_rComb (n : ℕ) : (rComb n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rComb, BinTree.size, ih, Nat.add_comm]

@[simp] theorem size_lComb (n : ℕ) : (lComb n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lComb, BinTree.size, ih, Nat.add_comm]

@[simp] theorem rsp_rComb (n : ℕ) : rSpine (rComb n) = n := by
  induction n <;> simp [rComb, rSpine, *]

@[simp] theorem lsp_lComb (n : ℕ) : lSpine (lComb n) = n := by
  induction n <;> simp [lComb, lSpine, *]

theorem spine_bounds (t : BinTree) : lSpine t ≤ t.size ∧ rSpine t ≤ t.size := by
  induction t with
  | leaf => exact ⟨le_rfl, le_rfl⟩
  | node l r hl hr => simp only [lSpine, rSpine, BinTree.size]; omega

theorem plugRight (l : BinTree) (k : ℕ) :
    RotSteps l.size (.node l (rComb k)) (rComb (l.size + k + 1)) := by
  induction l generalizing k with
  | leaf => simpa [BinTree.size, rComb] using RotSteps.refl (.node .leaf (rComb k))
  | node a b ia ib =>
    have h := RotSteps.step (.rotRight a b (rComb k))
      (appendSteps (liftRight (ib k) a) (ia (b.size + k + 1)))
    simpa only [BinTree.size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem plugLeft (k : ℕ) (r : BinTree) :
    RotSteps r.size (.node (lComb k) r) (lComb (k + r.size + 1)) := by
  induction r generalizing k with
  | leaf => simpa [BinTree.size, lComb] using RotSteps.refl (.node (lComb k) .leaf)
  | node a b ia ib =>
    have h := RotSteps.step (.rotLeft (lComb k) a b)
      (appendSteps (liftLeft (ia k) b) (ib (k + a.size + 1)))
    simpa only [BinTree.size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem toRight (t : BinTree) : RotSteps (t.size - rSpine t) t (rComb t.size) := by
  induction t with
  | leaf => exact .refl _
  | node l r _ ihr =>
    have h := appendSteps (liftRight ihr l) (plugRight l r.size)
    have hr := (spine_bounds r).2
    convert h using 1 <;> simp only [BinTree.size, rSpine] <;> congr 1 <;> omega

theorem toLeft (t : BinTree) : RotSteps (t.size - lSpine t) t (lComb t.size) := by
  induction t with
  | leaf => exact .refl _
  | node l r ihl _ =>
    have h := appendSteps (liftLeft ihl r) (plugLeft l.size r)
    have hl := (spine_bounds l).1
    convert h using 1 <;> simp only [BinTree.size, lSpine] <;> congr 1 <;> omega

/-- For each internal key in inorder, the number of triangles incident to it. -/
def scores : BinTree → List ℕ
  | .leaf => []
  | .node l r => scores l ++ (1 + rSpine l + lSpine r) :: scores r

@[simp] theorem scores_length (t : BinTree) : (scores t).length = t.size := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    simp only [scores, List.length_append, List.length_cons, hl, hr, BinTree.size]
    omega

theorem total_score (t : BinTree) :
    (scores t).sum + lSpine t + rSpine t = 3 * t.size := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    simp only [scores, List.sum_append, List.sum_cons, lSpine, rSpine, BinTree.size]
    omega

/-- The fan at internal key `i` has a right comb on its left and a left comb on its right. -/
def fan (n i : ℕ) := BinTree.node (rComb i) (lComb (n - (i + 1)))

theorem toFan (t : BinTree) (i : ℕ) (hi : i < t.size) :
    ∃ k, k + (scores t).getD i 0 = t.size ∧ RotSteps k t (fan t.size i) := by
  induction t generalizing i with
  | leaf => simp [BinTree.size] at hi
  | node l r hl hr =>
    have hsize : (node l r).size = 1 + l.size + r.size := rfl
    by_cases leftward : i < l.size
    · obtain ⟨k, hk, path⟩ := hl i leftward
      have hidx : i < (scores l).length := by simpa using leftward
      have hs : (scores (node l r)).getD i 0 = (scores l).getD i 0 :=
        List.getD_append _ _ _ _ hidx
      let a := rComb i
      let j := l.size - (i + 1)
      change RotSteps k l (.node a (lComb j)) at path
      have full := appendSteps (liftLeft path r)
        (RotSteps.step (.rotRight a (lComb j) r) (liftRight (plugLeft j r) a))
      refine ⟨k + (r.size + 1), by rw [hs, hsize]; omega, ?_⟩
      have hlast : (node l r).size - (i + 1) = j + r.size + 1 := by
        dsimp [j]; omega
      simpa only [fan, hlast, a] using full
    by_cases rootward : i = l.size
    · subst i
      have hs : (scores (node l r)).getD l.size 0 = 1 + rSpine l + lSpine r := by
        simp only [scores, List.getD_append_right _ _ _ _ (show (scores l).length ≤ l.size by simp),
          scores_length, Nat.sub_self, List.getD_cons_zero]
      have hll := (spine_bounds l).2
      have hrr := (spine_bounds r).1
      refine ⟨(l.size - rSpine l) + (r.size - lSpine r), by rw [hs, hsize]; omega, ?_⟩
      have hlast : (node l r).size - (l.size + 1) = r.size := by omega
      simpa only [fan, hlast] using
        appendSteps (liftLeft (toRight l) r) (liftRight (toLeft r) (rComb l.size))
    · let j := i - (l.size + 1)
      have hj : j < r.size := by dsimp [j]; omega
      obtain ⟨k, hk, path⟩ := hr j hj
      have hidx : (scores l).length ≤ i := by simpa using (show l.size ≤ i by omega)
      have hs : (scores (node l r)).getD i 0 = (scores r).getD j 0 := by
        rw [scores, List.getD_append_right _ _ _ _ hidx, scores_length,
          show i - l.size = j + 1 by dsimp [j]; omega, List.getD_cons_succ]
      let b := lComb (r.size - (j + 1))
      change RotSteps k r (.node (rComb j) b) at path
      have full := appendSteps (liftRight path l)
        (RotSteps.step (.rotLeft l (rComb j) b) (liftLeft (plugRight l j) b))
      refine ⟨k + (l.size + 1), by rw [hs, hsize]; omega, ?_⟩
      have hfirst : l.size + j + 1 = i := by dsimp [j]; omega
      have hlast : (node l r).size - (i + 1) = r.size - (j + 1) := by dsimp [j]; omega
      simpa only [fan, hlast, hfirst, b] using full

private theorem paired_scores_le (x y : List ℕ) (hlen : x.length = y.length)
    (h : ∀ i < x.length, x.getD i 0 + y.getD i 0 ≤ 5) : x.sum + y.sum ≤ 5 * x.length := by
  induction x generalizing y with
  | nil =>
    have hy : y = [] := by simpa using hlen.symm
    simp [hy]
  | cons a x ih =>
    cases y with
    | nil => simp at hlen
    | cons b y =>
      have h0 : a + b ≤ 5 := h 0 (by simp)
      have htail : x.sum + y.sum ≤ 5 * x.length := by
        apply ih y (by simpa using hlen)
        intro i hi
        exact h (i + 1) (by simpa using hi)
      simp only [List.sum_cons, List.length_cons]
      omega

/-- Two trees with at least eleven internal nodes admit a common fan
whose two rotation paths use at most `2*n - 6` rotations altogether. -/
theorem rotation_upper_paths {n : ℕ} (hn : 11 ≤ n) (x y : BinTree)
    (hx : x.size = n) (hy : y.size = n) : ∃ k ≤ 2 * n - 6, RotSteps k x y := by
  have hxl := spine_bounds x
  have hyl := spine_bounds y
  by_cases hleft : 6 ≤ lSpine x + lSpine y
  · have xp := toLeft x
    have yp := toLeft y
    rw [hx] at xp
    rw [hy] at yp
    exact ⟨_, by omega, appendSteps xp (reverseSteps yp)⟩
  by_cases hright : 6 ≤ rSpine x + rSpine y
  · have xp := toRight x
    have yp := toRight y
    rw [hx] at xp
    rw [hy] at yp
    exact ⟨_, by omega, appendSteps xp (reverseSteps yp)⟩
  have key : ∃ i < n, 6 ≤ (scores x).getD i 0 + (scores y).getD i 0 := by
    by_contra! h
    have hs := paired_scores_le (scores x) (scores y) (by simp [hx, hy]) (by
      intro i hi
      have := h i (by simpa [hx] using hi)
      omega)
    have htx := total_score x
    have hty := total_score y
    rw [scores_length, hx] at hs
    omega
  obtain ⟨i, hi, hscore⟩ := key
  obtain ⟨k, hk, hp⟩ := toFan x i (hx ▸ hi)
  obtain ⟨m, hm, hq⟩ := toFan y i (hy ▸ hi)
  rw [hx] at hp
  rw [hy] at hq
  exact ⟨k + m, by omega, appendSteps hp (reverseSteps hq)⟩

theorem rotation_upper {n : ℕ} (hn : 11 ≤ n) (x y : BinTree)
    (hx : x.size = n) (hy : y.size = n) : rotDist x y ≤ 2 * n - 6 := by
  obtain ⟨k, hk, hp⟩ := rotation_upper_paths hn x y hx hy
  exact (Nat.sInf_le (s := {j | RotSteps j x y}) hp).trans hk

theorem max_rotation_upper {n : ℕ} (hn : 11 ≤ n) : maxRotDist n ≤ 2 * n - 6 := by
  unfold maxRotDist
  apply csSup_le
  · exact ⟨_, rComb n, rComb n, size_rComb n, size_rComb n, rfl⟩
  · rintro d ⟨x, y, hx, hy, rfl⟩
    exact rotation_upper hn x y hx hy

end OMA.S_oeis_a005152.Upper

end

section

/-! Projection onto a fixed common chord, in the registered binary trees.
Leaves have inorder indices starting at zero. The chord encloses [lo, hi).
We keep the first leaf of this interval in the outer tree, then graft its
entire inner tree back into this distinguished position. -/

namespace A005152Chord

open OMA.S_oeis_a005152 A005152Lower

def keepIn (lo hi k : ℕ) : Bool := decide (lo ≤ k ∧ k < hi)
def keepOut (lo hi k : ℕ) : Bool := decide (k ≤ lo ∨ hi ≤ k)

@[simp] private theorem join_none (a : Option BinTree) : join a none = a := by cases a <;> rfl
@[simp] private theorem none_join (a : Option BinTree) : join none a = a := rfl

theorem leaves_pos (t : BinTree) : 0 < leaves t := by rw [leaves_eq_size_succ]; omega

private theorem restrict_none (f : ℕ → Bool) (t : BinTree) (o : ℕ)
    (h : ∀ k, o ≤ k → k < o + leaves t → f k = false) : restrict f t o = none := by
  induction t generalizing o with
  | leaf => simp [restrict, h o (by omega) (by simp [leaves])]
  | node l r hl hr =>
    simp only [leaves] at h
    rw [restrict, hl o (by intro k h1 h2; exact h k h1 (by omega)),
      hr (o + leaves l) (by intro k h1 h2; exact h k (by omega) (by omega))]
    rfl

private theorem restrict_some (f : ℕ → Bool) (t : BinTree) (o : ℕ)
    (h : ∀ k, o ≤ k → k < o + leaves t → f k = true) : restrict f t o = some t := by
  induction t generalizing o with
  | leaf => simp [restrict, h o (by omega) (by simp [leaves])]
  | node l r hl hr =>
    simp only [leaves] at h
    rw [restrict, hl o (by intro k h1 h2; exact h k h1 (by omega)),
      hr (o + leaves l) (by intro k h1 h2; exact h k (by omega) (by omega))]
    rfl

private theorem assoc_empty {a b c : Option BinTree} (h : a = none ∨ b = none ∨ c = none) :
    join (join a b) c = join a (join b c) := by
  rcases h with ha | hb | hc <;> simp [*]

private theorem root_stable (a b c : BinTree) (lo hi o : ℕ) :
    restrict (keepIn lo hi) (.node (.node a b) c) o =
      restrict (keepIn lo hi) (.node a (.node b c)) o ∨
    restrict (keepOut lo hi) (.node (.node a b) c) o =
      restrict (keepOut lo hi) (.node a (.node b c)) o := by
  simp only [restrict, leaves, Nat.add_assoc]
  by_cases ha : o + leaves a ≤ lo
  · left; apply assoc_empty; left
    apply restrict_none
    intro k hk h
    simp [keepIn]; omega
  by_cases hc : hi ≤ o + (leaves a + leaves b)
  · left; apply assoc_empty; right; right
    apply restrict_none
    intro k hk h
    simp [keepIn]; omega
  · right; apply assoc_empty; right; left
    apply restrict_none
    intro k hk h
    simp [keepOut]; omega

theorem step_stable {x y : BinTree} (step : RotStep x y) (lo hi o : ℕ) :
    restrict (keepIn lo hi) x o = restrict (keepIn lo hi) y o ∨
    restrict (keepOut lo hi) x o = restrict (keepOut lo hi) y o := by
  induction step generalizing o with
  | rotRight a b c => exact root_stable a b c lo hi o
  | rotLeft a b c => exact (root_stable a b c lo hi o).imp Eq.symm Eq.symm
  | inLeft h ih =>
    simp only [restrict, step_leaves h]
    rcases ih o with hh | hh
    · left; rw [hh]
    · right; rw [hh]
  | inRight h ih =>
    simp only [restrict]
    rcases ih _ with hh | hh
    · left; rw [hh]
    · right; rw [hh]

/-- Replace a leaf by a binary tree. Beyond the last index we use the last leaf. -/
def graft : BinTree → ℕ → BinTree → BinTree
  | .leaf, _, child => child
  | .node l r, i, child =>
      if i < leaves l then .node (graft l i child) r
      else .node l (graft r (i - leaves l) child)

theorem graft_inner (t : BinTree) (i : ℕ) {x y : BinTree} (h : RotStep x y) :
    RotStep (graft t i x) (graft t i y) := by
  induction t generalizing i with
  | leaf => exact h
  | node l r hl hr =>
    by_cases hlt : i < leaves l
    · simpa only [graft, if_pos hlt] using RotStep.inLeft (r := r) (hl i)
    · simpa only [graft, if_neg hlt] using RotStep.inRight (l := l) (hr (i - leaves l))

private theorem flip_symm {x y : BinTree} (h : RotStep x y) : RotStep y x := by
  induction h with
  | rotRight => exact .rotLeft _ _ _
  | rotLeft => exact .rotRight _ _ _
  | inLeft _ ih => exact .inLeft ih
  | inRight _ ih => exact .inRight ih

private theorem graft_rotate_right (a b c child : BinTree) (i : ℕ) :
    RotStep (graft (.node (.node a b) c) i child) (graft (.node a (.node b c)) i child) := by
  by_cases ha : i < leaves a
  · have hab : i < leaves a + leaves b := by omega
    simp only [graft, leaves, if_pos ha, if_pos hab]
    exact .rotRight _ _ _
  by_cases hab : i < leaves a + leaves b
  · have hb : i - leaves a < leaves b := by omega
    simp only [graft, leaves, if_neg ha, if_pos hab, if_pos hb]
    exact .rotRight _ _ _
  · have hb : ¬ i - leaves a < leaves b := by omega
    simp only [graft, leaves, if_neg ha, if_neg hab, if_neg hb, Nat.sub_sub]
    exact .rotRight _ _ _

theorem graft_outer {x y : BinTree} (h : RotStep x y) (i : ℕ) (child : BinTree) :
    RotStep (graft x i child) (graft y i child) := by
  induction h generalizing i with
  | rotRight a b c => exact graft_rotate_right a b c child i
  | rotLeft a b c => exact flip_symm (graft_rotate_right a b c child i)
  | @inLeft l l' r h ih =>
    by_cases hlt : i < leaves l'
    · simp only [graft, step_leaves h, if_pos hlt]; exact .inLeft (ih _)
    · simp only [graft, step_leaves h, if_neg hlt]; exact .inLeft h
  | @inRight l r r' h ih =>
    by_cases hlt : i < leaves l
    · simp only [graft, if_pos hlt]; exact .inRight h
    · simp only [graft, if_neg hlt]; exact .inRight (ih _)

def normalize (lo hi : ℕ) (t : BinTree) : BinTree :=
  graft (keepLeaves (keepOut lo hi) t) lo (keepLeaves (keepIn lo hi) t)

theorem normalize_step (lo hi : ℕ) {x y : BinTree} (h : RotStep x y) :
    normalize lo hi x = normalize lo hi y ∨ RotStep (normalize lo hi x) (normalize lo hi y) := by
  rcases step_stable h lo hi 0 with he | he
  · obtain eqin : keepLeaves (keepIn lo hi) x = keepLeaves (keepIn lo hi) y :=
      congrArg (fun v : Option BinTree => v.getD .leaf) he
    simp only [normalize, eqin]
    rcases keepLeaves_step (keepOut lo hi) h with eqout | move
    · left; rw [eqout]
    · exact Or.inr (graft_outer move _ _)
  · obtain eqout : keepLeaves (keepOut lo hi) x = keepLeaves (keepOut lo hi) y :=
      congrArg (fun v : Option BinTree => v.getD .leaf) he
    simp only [normalize, eqout]
    rcases keepLeaves_step (keepIn lo hi) h with eqin | move
    · left; rw [eqin]
    · exact Or.inr (graft_inner _ _ move)

/-- The tree contains a subtree whose leaves are exactly [lo, hi). -/
def HasChord (lo hi o : ℕ) : BinTree → Prop
  | .leaf => lo = o ∧ hi = o + 1
  | .node l r =>
      (lo = o ∧ hi = o + (leaves l + leaves r)) ∨
      HasChord lo hi o l ∨ HasChord lo hi (o + leaves l) r

theorem chord_range {lo hi o : ℕ} {t : BinTree} (hh : HasChord lo hi o t) :
    o ≤ lo ∧ lo < hi ∧ hi ≤ o + leaves t := by
  induction t generalizing o with
  | leaf => simp only [HasChord] at hh; simp only [leaves]; omega
  | node l r hl hr =>
    obtain h | h | h := hh
    · simp only [leaves]
      have := leaves_pos l
      omega
    · have := hl h; simp only [leaves]; omega
    · have := hr h; simp only [leaves]; omega

private theorem restrict_first (f : ℕ → Bool) (t : BinTree) (o : ℕ) (first : f o = true)
    (rest : ∀ k, o < k → k < o + leaves t → f k = false) : restrict f t o = some .leaf := by
  induction t generalizing o with
  | leaf => simp [restrict, first]
  | node l r hl hr =>
    have hpos := leaves_pos l
    simp only [leaves] at rest
    rw [restrict, hl o first (by intro k hk hh; exact rest k hk (by omega)),
      restrict_none f r _ (by intro k hk hh; exact rest k (by omega) (by omega))]
    rfl

private def Recovers (lo hi o : ℕ) (t : BinTree) : Prop :=
  ∃ a b, restrict (keepIn lo hi) t o = some a ∧ restrict (keepOut lo hi) t o = some b ∧
    lo - o < leaves b ∧ graft b (lo - o) a = t

private theorem recover_root (o : ℕ) (t : BinTree) : Recovers o (o + leaves t) o t := by
  refine ⟨t, .leaf, ?_, ?_, by simp [leaves], rfl⟩
  · apply restrict_some
    intro k hk ht
    simp [keepIn, hk, ht]
  · apply restrict_first
    · simp [keepOut]
    · intro k hk hh
      simp [keepOut]; omega

private theorem recover {lo hi o : ℕ} {t : BinTree} (h : HasChord lo hi o t) :
    Recovers lo hi o t := by
  induction t generalizing o with
  | leaf =>
    obtain ⟨rfl, rfl⟩ := h
    exact recover_root lo .leaf
  | node l r hl hr =>
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact recover_root lo (.node l r)
    · have hbound := chord_range h
      obtain ⟨a, b, ha, hb, hidx, he⟩ := hl h
      have hri : restrict (keepIn lo hi) r (o + leaves l) = none := by
        apply restrict_none; intro k hk ht; simp [keepIn]; omega
      have hro : restrict (keepOut lo hi) r (o + leaves l) = some r := by
        apply restrict_some; intro k hk ht; simp [keepOut]; omega
      refine ⟨a, .node b r, ?_, ?_, ?_, ?_⟩
      · simp only [restrict, ha, hri, join_none]
      · simp only [restrict, hb, hro, join]
      · simp only [leaves]; omega
      · simp only [graft, if_pos hidx, he]
    · have hbound := chord_range h
      obtain ⟨a, b, ha, hb, hidx, he⟩ := hr h
      have hli : restrict (keepIn lo hi) l o = none := by
        apply restrict_none; intro k hk ht; simp [keepIn]; omega
      have hlo : restrict (keepOut lo hi) l o = some l := by
        apply restrict_some; intro k hk ht; simp [keepOut]; omega
      refine ⟨a, .node l b, ?_, ?_, ?_, ?_⟩
      · simp only [restrict, ha, hli, none_join]
      · simp only [restrict, hb, hlo, join]
      · simp only [leaves]; omega
      · have hoff : ¬lo - o < leaves l := by omega
        simp only [graft, if_neg hoff, Nat.sub_sub, he]

theorem normalize_fixed {lo hi : ℕ} {t : BinTree} (h : HasChord lo hi 0 t) :
    normalize lo hi t = t := by
  obtain ⟨a, b, ha, hb, hi', ht⟩ := recover h
  simpa only [normalize, keepLeaves, ha, hb, Option.getD_some, Nat.sub_zero] using ht

private theorem entering_equal {x y : BinTree} (step : RotStep x y) (lo hi o : ℕ)
    (hx : ¬ HasChord lo hi o x) (hy : HasChord lo hi o y) :
    restrict (keepIn lo hi) x o = restrict (keepIn lo hi) y o ∧
    restrict (keepOut lo hi) x o = restrict (keepOut lo hi) y o := by
  induction step generalizing o with
  | rotRight a b c =>
    have entered : lo = o + leaves a ∧ hi = o + (leaves a + (leaves b + leaves c)) := by
      simp only [HasChord, leaves, Nat.add_assoc] at hx hy
      tauto
    rcases entered with ⟨rfl, rfl⟩
    simp only [restrict, leaves, Nat.add_assoc]
    constructor
    · apply assoc_empty; left
      apply restrict_none; intro k hk ht; simp [keepIn]; omega
    · apply assoc_empty; right; right
      have := leaves_pos b
      apply restrict_none; intro k hk ht; simp [keepOut]; omega
  | rotLeft a b c =>
    have entered : lo = o ∧ hi = o + (leaves a + leaves b) := by
      simp only [HasChord, leaves, Nat.add_assoc] at hx hy
      tauto
    rcases entered with ⟨rfl, rfl⟩
    simp only [restrict, leaves, Nat.add_assoc]
    constructor
    · symm; apply assoc_empty; right; right
      apply restrict_none; intro k hk ht; simp [keepIn]; omega
    · symm; apply assoc_empty; right; left
      have := leaves_pos a
      apply restrict_none; intro k hk ht; simp [keepOut]; omega
  | @inLeft l l' r step ih =>
    simp only [HasChord, step_leaves step] at hx hy
    obtain ⟨hi', ho'⟩ := ih o (by tauto) (by tauto)
    simp only [restrict, step_leaves step, hi', ho', and_self]
  | @inRight l r r' step ih =>
    simp only [HasChord, step_leaves step] at hx hy
    obtain ⟨hi', ho'⟩ := ih (o + leaves l) (by tauto) (by tauto)
    simp only [restrict, hi', ho', and_self]

theorem normalize_enter {lo hi : ℕ} {x y : BinTree} (h : RotStep x y)
    (hx : ¬ HasChord lo hi 0 x) (hy : HasChord lo hi 0 y) : normalize lo hi x = y := by
  obtain ⟨hin, hout⟩ := entering_equal h lo hi 0 hx hy
  calc
    normalize lo hi x = normalize lo hi y := by simp only [normalize, keepLeaves, hin, hout]
    _ = y := normalize_fixed hy

theorem normalize_path (lo hi : ℕ) {k : ℕ} {x y : BinTree} (p : RotSteps k x y) :
    ∃ j ≤ k, RotSteps j (normalize lo hi x) (normalize lo hi y) := by
  induction p with
  | refl => exact ⟨0, le_rfl, .refl _⟩
  | step step _ ih =>
    obtain ⟨j, hj, tail⟩ := ih
    rcases normalize_step lo hi step with he | ht
    · exact ⟨j, by omega, he ▸ tail⟩
    · exact ⟨j + 1, by omega, .step ht tail⟩

theorem normalize_short {lo hi : ℕ} {k : ℕ} {x y : BinTree} (p : RotSteps k x y)
    (hx : ¬HasChord lo hi 0 x) (hy : HasChord lo hi 0 y) :
    ∃ j < k, RotSteps j (normalize lo hi x) (normalize lo hi y) := by
  induction p with
  | refl => exact (hx hy).elim
  | @step k x u v first rest ih =>
    by_cases hu : HasChord lo hi 0 u
    · obtain ⟨j, hj, tail⟩ := normalize_path lo hi rest
      have he := (normalize_enter first hx hu).trans (normalize_fixed hu).symm
      exact ⟨j, by omega, he ▸ tail⟩
    · obtain ⟨j, hj, tail⟩ := ih hu hy
      rcases normalize_step lo hi first with he | ht
      · exact ⟨j, by omega, he ▸ tail⟩
      · exact ⟨j + 1, by omega, .step ht tail⟩

private theorem distance_le {k : ℕ} {x y : BinTree} (p : RotSteps k x y) : rotDist x y ≤ k :=
  Nat.sInf_le (s := {j | RotSteps j x y}) p

private theorem geodesic {x y : BinTree} (sz : x.size = y.size) : RotSteps (rotDist x y) x y := by
  have left := Upper.toRight x
  have right := Upper.toRight y
  rw [sz] at left
  exact Nat.sInf_mem (s := {j | RotSteps j x y})
    ⟨_, Upper.appendSteps left (Upper.reverseSteps right)⟩

/-- If a flip introduces a chord of the destination, a geodesic can begin
with that exact flip. This is Lemma 2 of Lionel Pournin's paper. -/
theorem prescribed_first {lo hi : ℕ} {x u y : BinTree} (sz : x.size = y.size)
    (flip : RotStep x u) (hx : ¬HasChord lo hi 0 x) (hu : HasChord lo hi 0 u)
    (hy : HasChord lo hi 0 y) :
    ∃ j, j + 1 = rotDist x y ∧ RotSteps j u y := by
  obtain ⟨j, hj, tail⟩ := normalize_short (geodesic sz) hx hy
  rw [normalize_enter flip hx hu, normalize_fixed hy] at tail
  have hmin := distance_le (.step flip tail)
  exact ⟨j, by omega, tail⟩

/-- Along every geodesic between two trees that contain a common chord,
every intermediate tree still contains it (Pournin, Lemma 3). -/
theorem geodesic_keeps_chord {lo hi i j : ℕ} {x u y : BinTree}
    (hx : HasChord lo hi 0 x) (hy : HasChord lo hi 0 y)
    (first : RotSteps i x u) (last : RotSteps j u y) (shortest : i + j = rotDist x y) :
    HasChord lo hi 0 u := by
  by_contra hu
  obtain ⟨a, ha, p⟩ := normalize_path lo hi first
  obtain ⟨b, hb, q⟩ := normalize_short last hu hy
  rw [normalize_fixed hx] at p
  rw [normalize_fixed hy] at q
  have bound := distance_le (Upper.appendSteps p q)
  omega

private theorem same_size {x y : BinTree} (p : RotStep x y) : x.size = y.size := by
  have := step_leaves p
  simpa only [leaves_eq_size_succ, Nat.add_right_cancel_iff] using this

private theorem path_same_size {x y : BinTree} {k : ℕ} (p : RotSteps k x y) : x.size = y.size := by
  induction p with
  | refl => rfl
  | step h _ ih => exact (same_size h).trans ih

/-- A path whose every flip inserts a chord present in the indicated tree. -/
inductive InsertsInto (target : BinTree) : ℕ → BinTree → BinTree → Prop
  | refl (x : BinTree) : InsertsInto target 0 x x
  | step {k lo hi : ℕ} {x u v : BinTree} (flip : RotStep x u)
      (hx : ¬HasChord lo hi 0 x) (hu : HasChord lo hi 0 u) (ht : HasChord lo hi 0 target)
      (rest : InsertsInto target k u v) : InsertsInto target (k + 1) x v

theorem InsertsInto.path {goal x u : BinTree} {k : ℕ} (h : InsertsInto goal k x u) :
    RotSteps k x u := by
  induction h with
  | refl => exact .refl _
  | step f _ _ _ _ ih => exact .step f ih

/-- All the indicated flips can begin one shortest path to the target. -/
theorem prescribed_prefix {goal x u : BinTree} {k : ℕ} (p : InsertsInto goal k x u)
    (sz : x.size = goal.size) : ∃ j, k + j = rotDist x goal ∧ RotSteps j u goal := by
  induction p with
  | refl x => exact ⟨_, Nat.zero_add _, geodesic sz⟩
  | @step k lo hi x v u f hx hv ht _ ih =>
    have hvsz : v.size = goal.size := (same_size f).symm.trans sz
    obtain ⟨m, hm, first⟩ := prescribed_first sz f hx hv ht
    have ob := distance_le first
    have ib := distance_le (RotSteps.step f (geodesic hvsz))
    obtain ⟨j, hj, path⟩ := ih hvsz
    exact ⟨j, by omega, path⟩

/-- Pournin's Theorem 2. It suffices that all the prescribed insertions are
present in a single intermediate tree of a shortest path to the destination. -/
theorem prescribed_at_intermediate {x y mid u : BinTree} {k a b : ℕ}
    (prescribed : InsertsInto mid k x u) (first : RotSteps a x mid)
    (last : RotSteps b mid y) (shortest : a + b = rotDist x y) :
    ∃ j, k + j = rotDist x y ∧ RotSteps j u y := by
  obtain ⟨j, hj, path⟩ := prescribed_prefix prescribed (path_same_size first)
  have bound := distance_le (Upper.appendSteps (geodesic (path_same_size first)) last)
  have cost := distance_le first
  exact ⟨j + b, by omega, Upper.appendSteps path last⟩

end A005152Chord

end

section

/-! The complementary three-flip case in Theorem 8 of Lionel Pournin,
*The diameter of associahedra*. We root at {2,3}, so the side {1,2} is the
rightmost leaf. -/

namespace A005152Branch

open OMA.S_oeis_a005152 A005152Lower A005152Chord PourninFamily.Edge
open PourninFamily (minusTail size_minusTail)

private theorem tree_size_step {x y : BinTree} (p : RotStep x y) : x.size = y.size := by
  have := step_leaves p
  simpa only [leaves_eq_size_succ, Nat.add_right_cancel_iff] using this

private theorem tree_size_path {x y : BinTree} {k : ℕ} (p : RotSteps k x y) : x.size = y.size := by
  induction p with
  | refl => rfl
  | step f _ ih => exact (tree_size_step f).trans ih

private theorem shortest {x y : BinTree} (sz : x.size = y.size) : RotSteps (rotDist x y) x y := by
  have h := Upper.toRight x
  rw [sz] at h
  exact Nat.sInf_mem (s := {s | RotSteps s x y})
    ⟨_, Upper.appendSteps h (Upper.reverseSteps (Upper.toRight y))⟩

private theorem unfold_counted {p : BinTree → BinTree} {k c : ℕ} {x y : BinTree}
    (h : Counted p k c x y) : RotSteps k x y := by
  induction h with
  | refl => exact .refl _
  | retained f _ _ ih | collapsed f _ _ ih => exact .step f ih

private theorem unchanged_if_zero {p : BinTree → BinTree} {v : BinTree → ℕ} {k c : ℕ}
    (rel : ∀ {x y}, RotStep x y → v x = v y ∨ p x = p y) {x y : BinTree}
    (path : Counted p k c x y) (hc : c = 0) : v x = v y := by
  induction path with
  | refl => rfl
  | retained f he _ ih => exact ((rel f).resolve_right he).trans (ih hc)
  | collapsed => omega

/-- The unique change in a monitored value along a path with at most one
collapsed rotation. -/
theorem single_change {p : BinTree → BinTree} {v : BinTree → ℕ} {k c : ℕ}
    (rel : ∀ {x y}, RotStep x y → v x = v y ∨ p x = p y) {x y : BinTree}
    (path : Counted p k c x y) (hc : c ≤ 1) (diff : v x ≠ v y) :
    ∃ a b u w, a + 1 + b = k ∧ RotSteps a x u ∧ RotStep u w ∧ RotSteps b w y ∧
      v u = v x ∧ v w = v y := by
  induction path with
  | refl => exact (diff rfl).elim
  | @retained k c x u y f he path ih =>
    have same := (rel f).resolve_right he
    obtain ⟨a, b, u', w, hab, first, step, last, l1, l2⟩ := ih hc (by simpa [← same] using diff)
    exact ⟨a+1, b, u', w, by omega, .step f first, step, last, l1.trans same.symm, l2⟩
  | @collapsed k c x u y f he path ih =>
    have same := unchanged_if_zero rel path (by omega)
    exact ⟨0, k, x, u, by omega, .refl _, f, unfold_counted path, rfl, same⟩

private theorem link_le (t : BinTree) : rightLink t ≤ t.size := by
  induction t with
  | leaf => exact le_rfl
  | node l r _ hr =>
    cases r with
    | leaf => simp only [rightLink, BinTree.size]; omega
    | node a b =>
      change rightLink (.node a b) ≤ 1 + l.size + (BinTree.node a b).size
      omega

private theorem inner_right_strict (l a b : BinTree) :
    rightLink (.node l (.node a b)) < (BinTree.node l (.node a b)).size := by
  have := link_le (.node a b)
  change rightLink (.node a b) < 1 + l.size + (BinTree.node a b).size
  omega

private theorem leaf_of_zero {t : BinTree} (h : t.size = 0) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node a b => simp only [BinTree.size] at h; omega

private theorem cherry_of_one {t : BinTree} (h : t.size = 1) : t = cherry := by
  cases t with
  | leaf => simp [BinTree.size] at h
  | node a b =>
    simp only [BinTree.size] at h
    rw [leaf_of_zero (show a.size = 0 by omega), leaf_of_zero (show b.size = 0 by omega)]
    rfl

private theorem three_shapes {t : BinTree} (h : t.size = 2) : t = right cherry ∨ t = left cherry := by
  cases t with
  | leaf => simp [BinTree.size] at h
  | node a b =>
    simp only [BinTree.size] at h
    by_cases ha : a.size = 0
    · rw [leaf_of_zero ha, cherry_of_one (show b.size = 1 by omega)]
      exact .inl rfl
    · rw [cherry_of_one (show a.size = 1 by omega), leaf_of_zero (show b.size = 0 by omega)]
      exact .inr rfl

/-- A change of link from three vertices in from the start to the start
itself forces the enacting flip to be a root rotation. -/
theorem forced_shape {x y : BinTree} (f : RotStep x y)
    (hx : rightLink x + 3 = x.size) (hy : rightLink y = y.size) :
    ∃ t, y = left (.node (right cherry) t) ∨ y = left (.node (left cherry) t) := by
  cases f with
  | rotRight a b c =>
    exact (by have := inner_right_strict a b c; omega)
  | rotLeft a b c =>
    cases c with
    | leaf =>
      simp only [rightLink, BinTree.size] at hx
      obtain rfl | rfl := three_shapes (t := a) (by omega)
      · exact ⟨b, .inl rfl⟩
      · exact ⟨b, .inr rfl⟩
    | node c d => have := inner_right_strict (.node a b) c d; omega
  | @inLeft l l' r _ =>
    cases r with
    | leaf => simp only [rightLink, BinTree.size] at hx; omega
    | node a b => have := inner_right_strict l' a b; omega
  | @inRight l r r' h =>
    cases r' with
    | leaf => cases h
    | node a b => have := inner_right_strict l a b; omega

private theorem link_minus (k : ℕ) : rightLink (minus (k+1)) + 3 = (minus (k+1)).size := by
  change (minusTail k).size + 1 + 3 = (minus (k+1)).size
  rw [size_minusTail, size_minus]

private theorem link_plus (k : ℕ) : rightLink (plus (k+1)) = (plus (k+1)).size := by
  change (bPlus k).size + 1 = 1 + (bPlus k).size + 0
  omega

abbrev Few (projection : BinTree → BinTree) (n : ℕ) (x y : BinTree) : Prop :=
  ∀ c, Counted projection (rotDist x y) c x y → c ≤ n

theorem middle_case (k : ℕ) (few : Few dropRight 1 (minus (k+1)) (plus (k+1))) :
    ∃ a b mid t, a+b = rotDist (minus (k+1)) (plus (k+1)) ∧
      RotSteps a (minus (k+1)) mid ∧ RotSteps b mid (plus (k+1)) ∧
      (mid = left (.node (right cherry) t) ∨ mid = left (.node (left cherry) t)) := by
  have sz : (minus (k+1)).size = (plus (k+1)).size := by rw [size_minus, size_plus]
  obtain ⟨c, hpath⟩ := exists_counted dropRight (shortest sz)
  have lm := link_minus k
  have lp := link_plus k
  obtain ⟨a,b,u,v, hab, first, f, last, lu, lv⟩ :=
    single_change rightLink_step hpath (few c hpath) (by omega)
  have s1 := tree_size_path first
  have s2 := tree_size_path last
  obtain ⟨t, he⟩ := forced_shape f (by omega) (by omega)
  exact ⟨a+1,b,v,t,hab,Upper.appendSteps first (Upper.single f),last,he⟩

private theorem before_subtree {lo hi o : ℕ} {t : BinTree} (hlt : lo < o) :
    ¬HasChord lo hi o t := fun h => (Nat.not_le_of_gt hlt) (chord_range h).1

private theorem b_insertions (k : ℕ) (t : BinTree) (ht : t.size = k + 2) :
    InsertsInto (left (.node (right cherry) t)) 3 (minus (k+1)) (left (bMinus k)) := by
  have htail : leaves (minusTail k) = k+3 := by rw [leaves_eq_size_succ, size_minusTail]
  have htr : leaves t = k+3 := by rw [leaves_eq_size_succ, ht]
  refine .step (lo := 1) (hi := 3) (b_first_step k) ?_ ?_ ?_ <|
    .step (lo := 0) (hi := 3) (b_second_step k) ?_ ?_ ?_ <|
    .step (lo := 0) (hi := k+6) (b_third_step k) ?_ ?_ ?_ (.refl _)
  all_goals simp [minus, bFirst, bSecond, bMinus, left, right, cherry, HasChord,
    leaves, htail, htr, before_subtree] <;> omega

private theorem c_insertions (k : ℕ) (t : BinTree) (ht : t.size = k + 2) :
    InsertsInto (left (.node (left cherry) t)) 3 (minus (k+1)) (left (cMinus k)) := by
  have htail : leaves (minusTail k) = k+3 := by rw [leaves_eq_size_succ, size_minusTail]
  have htr : leaves t = k+3 := by rw [leaves_eq_size_succ, ht]
  refine .step (lo := 0) (hi := 2) (c_first_step k) ?_ ?_ ?_ <|
    .step (lo := 0) (hi := 3) (c_second_step k) ?_ ?_ ?_ <|
    .step (lo := 0) (hi := k+6) (c_third_step k) ?_ ?_ ?_ (.refl _)
  all_goals simp [minus, cFirst, cSecond, cMinus, left, right, cherry, HasChord,
    leaves, htail, htr, before_subtree] <;> omega

private theorem ear_eq_iff {x y : BinTree} (f : RotStep x y) :
    dropLeft (left x) = dropLeft (left y) ↔ dropLeft x = dropLeft y := by
  cases x <;> cases y
  · cases f
  · cases f
  · cases f
  · simp only [left, dropLeft, BinTree.node.injEq, and_true]

private theorem counted_ear {j c : ℕ} {x y : BinTree} (p : Counted dropLeft j c x y) :
    Counted dropLeft j c (left x) (left y) := by
  induction p with
  | refl => exact .refl _
  | retained f he _ ih => exact .retained (.inLeft f) (fun e => he ((ear_eq_iff f).mp e)) ih
  | collapsed f he _ ih => exact .collapsed (.inLeft f) ((ear_eq_iff f).mpr he) ih

private theorem counted_B (k : ℕ) {j c : ℕ} (p : Counted dropLeft j c (bMinus k) (bPlus k)) :
    Counted dropLeft (j+3) (c+1) (minus (k+1)) (plus (k+1)) :=
  .retained (b_first_step k) (b_first_retained k)
    (.collapsed (b_second_step k) (b_second_collapses k)
      (.retained (b_third_step k) (b_third_retained k) (counted_ear p)))

private theorem counted_C (k : ℕ) {j c : ℕ} (p : Counted dropLeft j c (cMinus k) (bPlus k)) :
    Counted dropLeft (j+3) (c+1) (minus (k+1)) (plus (k+1)) :=
  .collapsed (c_first_step k) (c_first_collapses k)
    (.retained (c_second_step k) (c_second_retained k)
      (.retained (c_third_step k) (c_third_retained k) (counted_ear p)))

private theorem finish {x u v : BinTree} {j : ℕ} (sz : u.size = v.size)
    (pre : RotSteps 3 x (left u)) (optimal : 3 + j = rotDist x (left v))
    (tail : RotSteps j (left u) (left v)) (few : Few dropLeft 2 x (left v))
    (lift : ∀ {m c}, Counted dropLeft m c u v → Counted dropLeft (m+3) (c+1) x (left v)) :
    rotDist x (left v) = rotDist u v + 3 ∧ Few dropLeft 1 u v := by
  have lower := common_ear_lower tail
  have alt := Upper.appendSteps pre (Upper.liftLeft (shortest sz) .leaf)
  have upper : rotDist x (left v) ≤ 3 + rotDist u v := Nat.sInf_le alt
  have heq : rotDist x (left v) = rotDist u v + 3 := by omega
  refine ⟨heq, ?_⟩
  intro c p
  have p' := lift p
  rw [← heq] at p'
  have := few (c+1) p'
  omega

/-- Theorem 8, with the universal geodesic incidence bounds expressed by
counted paths under the leftmost and rightmost leaf deletions. -/
theorem three_flip_branch (k : ℕ)
    (right_few : Few dropRight 1 (minus (k+1)) (plus (k+1)))
    (left_few : Few dropLeft 2 (minus (k+1)) (plus (k+1))) :
    (rotDist (minus (k+1)) (plus (k+1)) = rotDist (bMinus k) (bPlus k) + 3 ∧
      Few dropLeft 1 (bMinus k) (bPlus k)) ∨
    (rotDist (minus (k+1)) (plus (k+1)) = rotDist (cMinus k) (bPlus k) + 3 ∧
      Few dropLeft 1 (cMinus k) (bPlus k)) := by
  obtain ⟨a, b, mid, t, hlen, first, last, heq⟩ := middle_case k right_few
  have hsize := tree_size_path first
  rw [size_minus] at hsize
  rcases heq with rfl | rfl
  · simp only [left, right, cherry, BinTree.size] at hsize
    obtain ⟨j, hj, tail⟩ :=
      prescribed_at_intermediate (b_insertions k t (by omega)) first last hlen
    exact Or.inl (finish ((size_bMinus k).trans (size_bPlus k).symm) (prefix_B k) hj tail left_few (counted_B k))
  · simp only [left, cherry, BinTree.size] at hsize
    obtain ⟨j, hj, tail⟩ :=
      prescribed_at_intermediate (c_insertions k t (by omega)) first last hlen
    exact Or.inr (finish ((size_cMinus k).trans (size_bPlus k).symm) (prefix_C k) hj tail left_few (counted_C k))

end A005152Branch

end

section

namespace A005152Stages

open OMA.S_oeis_a005152 A005152Lower A005152Transfer A005152Weighted A005152Masks
open A005152Gap A005152Branch A005152Bridge PourninFamily.Edge

theorem firstB {k : ℕ} {x y : BinTree} (hsz : x.size = y.size) (hx : leaves x = k + 11)
    (few : Few (keepLeaves watch) 1 x y)
    (sx : keepLeaves (screenB k) x = startB) (sy : keepLeaves (screenB k) y = goalB) :
    rotDist (keepLeaves maskB x) (keepLeaves maskB y) + 4 ≤ rotDist x y := by
  have hd : Compatible (screenB k) deleteB deleteB (leaves x) := hx ▸ compatible_B k
  have hw : Compatible (screenB k) watch watch (leaves x) := hx ▸ compatible_watchB k
  have pot := potentialB
  rw [← sx, ← sy] at pot
  have h := distance_bound (screenB k) deleteB watch deleteB watch 4 8 1 hsz
    hd.1 hd.2 hw.1 hw.2 (Or.inr few) pot
  change rotDist (keepLeaves deleteB x) (keepLeaves deleteB y) + 4 ≤ _
  omega

theorem firstC {k : ℕ} {x y : BinTree} (hsz : x.size = y.size) (hx : leaves x = k + 11)
    (few : Few (keepLeaves watch) 1 x y)
    (sx : keepLeaves (screenC k) x = startC) (sy : keepLeaves (screenC k) y = goalC) :
    rotDist (keepLeaves maskC x) (keepLeaves maskC y) + 2 ≤ rotDist x y := by
  have hd : Compatible (screenC k) deleteC deleteC (leaves x) := hx ▸ compatible_C k
  have hw : Compatible (screenC k) watch watch (leaves x) := hx ▸ compatible_watchC k
  have pot := potentialC
  rw [← sx, ← sy] at pot
  have h := distance_bound (screenC k) deleteC watch deleteC watch 2 4 1 hsz
    hd.1 hd.2 hw.1 hw.2 (Or.inr few) pot
  change rotDist (keepLeaves deleteC x) (keepLeaves deleteC y) + 2 ≤ _
  omega

theorem lastStage (q : ℕ) (screen : Mask) {x y : BinTree} (hsz : x.size = y.size)
    (d : Compatible screen four (cutEnd q) (leaves x))
    (sx : keepLeaves screen x = startEnd) (sy : keepLeaves screen y = goalEnd) :
    rotDist (keepLeaves (cutEnd q) x) (keepLeaves (cutEnd q) y) + 5 ≤ rotDist x y := by
  obtain ⟨f, hc, he⟩ := potentialEnd
  rw [← sx, ← sy] at he
  have equiv : keepLeaves A005152Masks.four = keepFirstFour := rfl
  have step {a b : BinTree} (e : RotStep a b) :
      f a ≤ hit (keepLeaves A005152Masks.four) a b +
        0 * hit (keepLeaves A005152Masks.four) a b + f b := by
    rw [equiv, Nat.zero_mul, Nat.add_zero]
    exact hc e
  have h := distance_bound screen (cutEnd q) (cutEnd q) A005152Masks.four A005152Masks.four 0 5 0 hsz
    d.1 d.2 d.1 d.2 (Or.inl rfl) ⟨f, step, he⟩
  simpa using h

theorem projected_sizes (d : Mask) {x y : BinTree} (h : x.size = y.size) :
    (keepLeaves d x).size = (keepLeaves d y).size := by
  obtain ⟨_, path⟩ := connected h
  obtain ⟨_, _, p⟩ := trace_of_steps path
  have projected := (p.project (keepLeaves d) (keepLeaves_step d)).steps
  have preserved {a b : BinTree} {n : ℕ} (e : RotSteps n a b) : leaves a = leaves b := by
    induction e with
    | refl => rfl
    | step h _ ih => exact (step_leaves h).trans ih
  have := preserved projected
  simpa [leaves_eq_size_succ] using this

theorem reroot_size_aux (x a : BinTree) : (rerootAux x a).size = x.size + a.size := by
  induction x generalizing a with
  | leaf => simp [rerootAux, BinTree.size]
  | node l r hl _ => simp only [rerootAux, hl, BinTree.size]; omega

theorem reroot_size (x : BinTree) : (reroot x).size = x.size := by
  simp [reroot, reroot_size_aux, BinTree.size]

theorem b_phase2_size (k : ℕ) :
    leaves (reroot (keepLeaves maskB (bMinus (k+5)))) = k+9 := by
  rw [leaves_eq_size_succ, reroot_size, bMinus_stage_first]
  simp only [right, BinTree.size, PourninFamily.size_minusTail]
  omega

theorem c_phase2_size (k : ℕ) :
    leaves (reroot (keepLeaves maskC (cMinus (k+5)))) = k+10 := by
  rw [leaves_eq_size_succ, reroot_size, cMinus_stage_first]
  simp only [cherry, BinTree.size, PourninFamily.size_minusTail]
  omega

theorem flip_distance_symm (x y : BinTree) : rotDist x y = rotDist y x := by
  apply congrArg sInf
  ext k
  exact ⟨Upper.reverseSteps, Upper.reverseSteps⟩

end A005152Stages

end

section

namespace PourninFamily.Edge

open OMA.S_oeis_a005152 A005152Lower A005152Masks A005152Weighted

private theorem mergeScreen {p : ℕ → Bool} {l r : BinTree} {i j : ℕ} {a b : Option BinTree}
    (hl : restrict p l i = a) (hr : restrict p r j = b) (h : i + leaves l = j) :
    restrict p (.node l r) i = join a b := by rw [restrict, h, hl, hr]

theorem screen_b_minus : ∀ k, keepLeaves (screenB k) (bMinus (k+5)) = startB
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | s+8 => by
    let u := (minusTail (s+1))
    have hu : leaves u = s+4 := by
      simp only [u, leaves_eq_size_succ, size_minusTail]
    change (restrict (screenB (s+8)) (BinTree.node (BinTree.node BinTree.leaf (BinTree.node BinTree.leaf BinTree.leaf)) (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node u BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf))) 0).getD .leaf = startB
    have v1 : restrict (screenB (s+8)) .leaf 0 = some BinTree.leaf := by
      simp [restrict, screenB]
    have v2 : restrict (screenB (s+8)) .leaf 1 = some BinTree.leaf := by
      simp [restrict, screenB]
    have v3 : restrict (screenB (s+8)) .leaf 2 = some BinTree.leaf := by
      simp [restrict, screenB]
    have v4 := mergeScreen v2 v3 rfl
    have v5 := mergeScreen v1 v4 rfl
    have v6 : restrict (screenB (s+8)) .leaf 3 = some BinTree.leaf := by
      simp [restrict, screenB]
    have v7 : restrict (screenB (s+8)) .leaf 4 = none := by
      simp [restrict, screenB]
    have v8 : restrict (screenB (s+8)) .leaf 5 = none := by
      simp [restrict, screenB]
    have v9 : restrict (screenB (s+8)) .leaf 6 = none := by
      simp [restrict, screenB]
    have v10 : restrict (screenB (s+8)) .leaf 7 = none := by
      simp [restrict, screenB]
    have v11 : restrict (screenB (s+8)) .leaf 8 = none := by
      simp [restrict, screenB]
    have v12 : restrict (screenB (s+8)) u 9 = none := by
      apply restrict_none_local
      intro j hlo hhi; rw [hu] at hhi; simp [screenB]; omega
    have v13 : restrict (screenB (s+8)) .leaf (s+13) = none := by
      simp [restrict, screenB]
    have v14 := mergeScreen v12 v13 (by simp only [hu]; omega)
    have v15 := mergeScreen v11 v14 rfl
    have v16 : restrict (screenB (s+8)) .leaf (s+14) = some BinTree.leaf := by
      simp [restrict, screenB]
    have v17 := mergeScreen v15 v16 (by simp only [leaves, hu]; omega)
    have v18 := mergeScreen v10 v17 rfl
    have v19 : restrict (screenB (s+8)) .leaf (s+15) = some BinTree.leaf := by
      simp [restrict, screenB]
    have v20 := mergeScreen v18 v19 (by simp only [leaves, hu]; omega)
    have v21 := mergeScreen v9 v20 rfl
    have v22 : restrict (screenB (s+8)) .leaf (s+16) = none := by
      simp [restrict, screenB]
    have v23 := mergeScreen v21 v22 (by simp only [leaves, hu]; omega)
    have v24 := mergeScreen v8 v23 rfl
    have v25 : restrict (screenB (s+8)) .leaf (s+17) = none := by
      simp [restrict, screenB]
    have v26 := mergeScreen v24 v25 (by simp only [leaves, hu]; omega)
    have v27 := mergeScreen v7 v26 rfl
    have v28 : restrict (screenB (s+8)) .leaf (s+18) = none := by
      simp [restrict, screenB]
    have v29 := mergeScreen v27 v28 (by simp only [leaves, hu]; omega)
    have v30 := mergeScreen v6 v29 rfl
    have v31 := mergeScreen v5 v30 rfl
    rw [v31]
    rfl

theorem screen_c_minus : ∀ k, keepLeaves (screenC k) (cMinus (k+5)) = startC
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | s+8 => by
    let u := (minusTail (s+1))
    have hu : leaves u = s+4 := by
      simp only [u, leaves_eq_size_succ, size_minusTail]
    change (restrict (screenC (s+8)) (BinTree.node (BinTree.node (BinTree.node BinTree.leaf BinTree.leaf) BinTree.leaf) (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node u BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf))) 0).getD .leaf = startC
    have v1 : restrict (screenC (s+8)) .leaf 0 = some BinTree.leaf := by
      simp [restrict, screenC]
    have v2 : restrict (screenC (s+8)) .leaf 1 = some BinTree.leaf := by
      simp [restrict, screenC]
    have v3 := mergeScreen v1 v2 rfl
    have v4 : restrict (screenC (s+8)) .leaf 2 = some BinTree.leaf := by
      simp [restrict, screenC]
    have v5 := mergeScreen v3 v4 rfl
    have v6 : restrict (screenC (s+8)) .leaf 3 = none := by
      simp [restrict, screenC]
    have v7 : restrict (screenC (s+8)) .leaf 4 = none := by
      simp [restrict, screenC]
    have v8 : restrict (screenC (s+8)) .leaf 5 = none := by
      simp [restrict, screenC]
    have v9 : restrict (screenC (s+8)) .leaf 6 = none := by
      simp [restrict, screenC]
    have v10 : restrict (screenC (s+8)) .leaf 7 = none := by
      simp [restrict, screenC]
    have v11 : restrict (screenC (s+8)) .leaf 8 = none := by
      simp [restrict, screenC]
    have v12 : restrict (screenC (s+8)) u 9 = none := by
      apply restrict_none_local
      intro j hlo hhi; rw [hu] at hhi; simp [screenC]; omega
    have v13 : restrict (screenC (s+8)) .leaf (s+13) = none := by
      simp [restrict, screenC]
    have v14 := mergeScreen v12 v13 (by simp only [hu]; omega)
    have v15 := mergeScreen v11 v14 rfl
    have v16 : restrict (screenC (s+8)) .leaf (s+14) = none := by
      simp [restrict, screenC]
    have v17 := mergeScreen v15 v16 (by simp only [leaves, hu]; omega)
    have v18 := mergeScreen v10 v17 rfl
    have v19 : restrict (screenC (s+8)) .leaf (s+15) = some BinTree.leaf := by
      simp [restrict, screenC]
    have v20 := mergeScreen v18 v19 (by simp only [leaves, hu]; omega)
    have v21 := mergeScreen v9 v20 rfl
    have v22 : restrict (screenC (s+8)) .leaf (s+16) = none := by
      simp [restrict, screenC]
    have v23 := mergeScreen v21 v22 (by simp only [leaves, hu]; omega)
    have v24 := mergeScreen v8 v23 rfl
    have v25 : restrict (screenC (s+8)) .leaf (s+17) = none := by
      simp [restrict, screenC]
    have v26 := mergeScreen v24 v25 (by simp only [leaves, hu]; omega)
    have v27 := mergeScreen v7 v26 rfl
    have v28 : restrict (screenC (s+8)) .leaf (s+18) = none := by
      simp [restrict, screenC]
    have v29 := mergeScreen v27 v28 (by simp only [leaves, hu]; omega)
    have v30 := mergeScreen v6 v29 rfl
    have v31 := mergeScreen v5 v30 rfl
    rw [v31]
    rfl

theorem screen_b_plus : ∀ k, keepLeaves (screenB k) (bPlus (k+5)) = goalB
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | s+8 => by
    let u := (mirror (minusTail s))
    have hu : leaves u = s+3 := by
      simp only [u, leaves_eq_size_succ, size_mirror, size_minusTail]
    change (restrict (screenB (s+8)) (BinTree.node (BinTree.node (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf u) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf) BinTree.leaf) BinTree.leaf) 0).getD .leaf = goalB
    have v1 : restrict (screenB (s+8)) .leaf 0 = some BinTree.leaf := by
      simp [restrict, screenB]
    have v2 : restrict (screenB (s+8)) .leaf 1 = some BinTree.leaf := by
      simp [restrict, screenB]
    have v3 : restrict (screenB (s+8)) .leaf 2 = some BinTree.leaf := by
      simp [restrict, screenB]
    have v4 : restrict (screenB (s+8)) .leaf 3 = some BinTree.leaf := by
      simp [restrict, screenB]
    have v5 : restrict (screenB (s+8)) .leaf 4 = none := by
      simp [restrict, screenB]
    have v6 : restrict (screenB (s+8)) .leaf 5 = none := by
      simp [restrict, screenB]
    have v7 : restrict (screenB (s+8)) .leaf 6 = none := by
      simp [restrict, screenB]
    have v8 : restrict (screenB (s+8)) u 7 = none := by
      apply restrict_none_local
      intro j hlo hhi; rw [hu] at hhi; simp [screenB]; omega
    have v9 := mergeScreen v7 v8 rfl
    have v10 : restrict (screenB (s+8)) .leaf (s+10) = none := by
      simp [restrict, screenB]
    have v11 := mergeScreen v9 v10 (by simp only [leaves, hu]; omega)
    have v12 := mergeScreen v6 v11 rfl
    have v13 : restrict (screenB (s+8)) .leaf (s+11) = none := by
      simp [restrict, screenB]
    have v14 := mergeScreen v12 v13 (by simp only [leaves, hu]; omega)
    have v15 := mergeScreen v5 v14 rfl
    have v16 : restrict (screenB (s+8)) .leaf (s+12) = none := by
      simp [restrict, screenB]
    have v17 := mergeScreen v15 v16 (by simp only [leaves, hu]; omega)
    have v18 := mergeScreen v4 v17 rfl
    have v19 : restrict (screenB (s+8)) .leaf (s+13) = none := by
      simp [restrict, screenB]
    have v20 := mergeScreen v18 v19 (by simp only [leaves, hu]; omega)
    have v21 := mergeScreen v3 v20 rfl
    have v22 : restrict (screenB (s+8)) .leaf (s+14) = some BinTree.leaf := by
      simp [restrict, screenB]
    have v23 := mergeScreen v21 v22 (by simp only [leaves, hu]; omega)
    have v24 := mergeScreen v2 v23 rfl
    have v25 : restrict (screenB (s+8)) .leaf (s+15) = some BinTree.leaf := by
      simp [restrict, screenB]
    have v26 := mergeScreen v24 v25 (by simp only [leaves, hu]; omega)
    have v27 := mergeScreen v1 v26 rfl
    have v28 : restrict (screenB (s+8)) .leaf (s+16) = none := by
      simp [restrict, screenB]
    have v29 := mergeScreen v27 v28 (by simp only [leaves, hu]; omega)
    have v30 : restrict (screenB (s+8)) .leaf (s+17) = none := by
      simp [restrict, screenB]
    have v31 := mergeScreen v29 v30 (by simp only [leaves, hu]; omega)
    have v32 : restrict (screenB (s+8)) .leaf (s+18) = none := by
      simp [restrict, screenB]
    have v33 := mergeScreen v31 v32 (by simp only [leaves, hu]; omega)
    rw [v33]
    rfl

theorem screen_c_plus : ∀ k, keepLeaves (screenC k) (bPlus (k+5)) = goalC
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | s+8 => by
    let u := (mirror (minusTail s))
    have hu : leaves u = s+3 := by
      simp only [u, leaves_eq_size_succ, size_mirror, size_minusTail]
    change (restrict (screenC (s+8)) (BinTree.node (BinTree.node (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf u) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf) BinTree.leaf) BinTree.leaf) 0).getD .leaf = goalC
    have v1 : restrict (screenC (s+8)) .leaf 0 = some BinTree.leaf := by
      simp [restrict, screenC]
    have v2 : restrict (screenC (s+8)) .leaf 1 = some BinTree.leaf := by
      simp [restrict, screenC]
    have v3 : restrict (screenC (s+8)) .leaf 2 = some BinTree.leaf := by
      simp [restrict, screenC]
    have v4 : restrict (screenC (s+8)) .leaf 3 = none := by
      simp [restrict, screenC]
    have v5 : restrict (screenC (s+8)) .leaf 4 = none := by
      simp [restrict, screenC]
    have v6 : restrict (screenC (s+8)) .leaf 5 = none := by
      simp [restrict, screenC]
    have v7 : restrict (screenC (s+8)) .leaf 6 = none := by
      simp [restrict, screenC]
    have v8 : restrict (screenC (s+8)) u 7 = none := by
      apply restrict_none_local
      intro j hlo hhi; rw [hu] at hhi; simp [screenC]; omega
    have v9 := mergeScreen v7 v8 rfl
    have v10 : restrict (screenC (s+8)) .leaf (s+10) = none := by
      simp [restrict, screenC]
    have v11 := mergeScreen v9 v10 (by simp only [leaves, hu]; omega)
    have v12 := mergeScreen v6 v11 rfl
    have v13 : restrict (screenC (s+8)) .leaf (s+11) = none := by
      simp [restrict, screenC]
    have v14 := mergeScreen v12 v13 (by simp only [leaves, hu]; omega)
    have v15 := mergeScreen v5 v14 rfl
    have v16 : restrict (screenC (s+8)) .leaf (s+12) = none := by
      simp [restrict, screenC]
    have v17 := mergeScreen v15 v16 (by simp only [leaves, hu]; omega)
    have v18 := mergeScreen v4 v17 rfl
    have v19 : restrict (screenC (s+8)) .leaf (s+13) = none := by
      simp [restrict, screenC]
    have v20 := mergeScreen v18 v19 (by simp only [leaves, hu]; omega)
    have v21 := mergeScreen v3 v20 rfl
    have v22 : restrict (screenC (s+8)) .leaf (s+14) = none := by
      simp [restrict, screenC]
    have v23 := mergeScreen v21 v22 (by simp only [leaves, hu]; omega)
    have v24 := mergeScreen v2 v23 rfl
    have v25 : restrict (screenC (s+8)) .leaf (s+15) = some BinTree.leaf := by
      simp [restrict, screenC]
    have v26 := mergeScreen v24 v25 (by simp only [leaves, hu]; omega)
    have v27 := mergeScreen v1 v26 rfl
    have v28 : restrict (screenC (s+8)) .leaf (s+16) = none := by
      simp [restrict, screenC]
    have v29 := mergeScreen v27 v28 (by simp only [leaves, hu]; omega)
    have v30 : restrict (screenC (s+8)) .leaf (s+17) = none := by
      simp [restrict, screenC]
    have v31 := mergeScreen v29 v30 (by simp only [leaves, hu]; omega)
    have v32 : restrict (screenC (s+8)) .leaf (s+18) = none := by
      simp [restrict, screenC]
    have v33 := mergeScreen v31 v32 (by simp only [leaves, hu]; omega)
    rw [v33]
    rfl

theorem end_b_minus : ∀ k, keepLeaves (endB (k+10)) (reroot (keepLeaves maskB (bMinus (k+5)))) = startEnd
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | s+8 => by
    let u := (minusTail (s+1))
    have hu : leaves u = s+4 := by
      simp only [u, leaves_eq_size_succ, size_minusTail]
    rw [bMinus_stage_first]
    change (restrict (endB ((s+8)+10)) (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node u BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf) 0).getD .leaf = startEnd
    have v1 : restrict (endB ((s+8)+10)) .leaf 0 = some BinTree.leaf := by
      simp [restrict, endB]
    have v2 : restrict (endB ((s+8)+10)) .leaf 1 = some BinTree.leaf := by
      simp [restrict, endB]
    have v3 : restrict (endB ((s+8)+10)) .leaf 2 = some BinTree.leaf := by
      simp [restrict, endB]
    have v4 : restrict (endB ((s+8)+10)) .leaf 3 = none := by
      simp [restrict, endB]
    have v5 : restrict (endB ((s+8)+10)) .leaf 4 = none := by
      simp [restrict, endB]
    have v6 : restrict (endB ((s+8)+10)) .leaf 5 = none := by
      simp [restrict, endB]
    have v7 : restrict (endB ((s+8)+10)) u 6 = none := by
      apply restrict_none_local
      intro j hlo hhi; rw [hu] at hhi; simp [endB]; omega
    have v8 : restrict (endB ((s+8)+10)) .leaf (s+10) = none := by
      simp [restrict, endB]
    have v9 := mergeScreen v7 v8 (by simp only [hu]; omega)
    have v10 := mergeScreen v6 v9 rfl
    have v11 : restrict (endB ((s+8)+10)) .leaf (s+11) = none := by
      simp [restrict, endB]
    have v12 := mergeScreen v10 v11 (by simp only [leaves, hu]; omega)
    have v13 := mergeScreen v5 v12 rfl
    have v14 : restrict (endB ((s+8)+10)) .leaf (s+12) = none := by
      simp [restrict, endB]
    have v15 := mergeScreen v13 v14 (by simp only [leaves, hu]; omega)
    have v16 := mergeScreen v4 v15 rfl
    have v17 : restrict (endB ((s+8)+10)) .leaf (s+13) = some BinTree.leaf := by
      simp [restrict, endB]
    have v18 := mergeScreen v16 v17 (by simp only [leaves, hu]; omega)
    have v19 := mergeScreen v3 v18 rfl
    have v20 : restrict (endB ((s+8)+10)) .leaf (s+14) = some BinTree.leaf := by
      simp [restrict, endB]
    have v21 := mergeScreen v19 v20 (by simp only [leaves, hu]; omega)
    have v22 := mergeScreen v2 v21 rfl
    have v23 : restrict (endB ((s+8)+10)) .leaf (s+15) = some BinTree.leaf := by
      simp [restrict, endB]
    have v24 := mergeScreen v22 v23 (by simp only [leaves, hu]; omega)
    have v25 := mergeScreen v1 v24 rfl
    have v26 : restrict (endB ((s+8)+10)) .leaf (s+16) = some BinTree.leaf := by
      simp [restrict, endB]
    have v27 := mergeScreen v25 v26 (by simp only [leaves, hu]; omega)
    rw [v27]
    rfl

theorem end_c_minus : ∀ k, keepLeaves (endC (k+11)) (reroot (keepLeaves maskC (cMinus (k+5)))) = startEnd
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | s+8 => by
    let u := (minusTail (s+1))
    have hu : leaves u = s+4 := by
      simp only [u, leaves_eq_size_succ, size_minusTail]
    rw [cMinus_stage_first]
    change (restrict (endC ((s+8)+11)) (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node u BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) 0).getD .leaf = startEnd
    have v1 : restrict (endC ((s+8)+11)) .leaf 0 = none := by
      simp [restrict, endC]
    have v2 : restrict (endC ((s+8)+11)) .leaf 1 = some BinTree.leaf := by
      simp [restrict, endC]
    have v3 : restrict (endC ((s+8)+11)) .leaf 2 = some BinTree.leaf := by
      simp [restrict, endC]
    have v4 : restrict (endC ((s+8)+11)) .leaf 3 = some BinTree.leaf := by
      simp [restrict, endC]
    have v5 : restrict (endC ((s+8)+11)) .leaf 4 = none := by
      simp [restrict, endC]
    have v6 : restrict (endC ((s+8)+11)) .leaf 5 = none := by
      simp [restrict, endC]
    have v7 : restrict (endC ((s+8)+11)) .leaf 6 = none := by
      simp [restrict, endC]
    have v8 : restrict (endC ((s+8)+11)) u 7 = none := by
      apply restrict_none_local
      intro j hlo hhi; rw [hu] at hhi; simp [endC]; omega
    have v9 : restrict (endC ((s+8)+11)) .leaf (s+11) = none := by
      simp [restrict, endC]
    have v10 := mergeScreen v8 v9 (by simp only [hu]; omega)
    have v11 := mergeScreen v7 v10 rfl
    have v12 : restrict (endC ((s+8)+11)) .leaf (s+12) = none := by
      simp [restrict, endC]
    have v13 := mergeScreen v11 v12 (by simp only [leaves, hu]; omega)
    have v14 := mergeScreen v6 v13 rfl
    have v15 : restrict (endC ((s+8)+11)) .leaf (s+13) = none := by
      simp [restrict, endC]
    have v16 := mergeScreen v14 v15 (by simp only [leaves, hu]; omega)
    have v17 := mergeScreen v5 v16 rfl
    have v18 : restrict (endC ((s+8)+11)) .leaf (s+14) = some BinTree.leaf := by
      simp [restrict, endC]
    have v19 := mergeScreen v17 v18 (by simp only [leaves, hu]; omega)
    have v20 := mergeScreen v4 v19 rfl
    have v21 : restrict (endC ((s+8)+11)) .leaf (s+15) = some BinTree.leaf := by
      simp [restrict, endC]
    have v22 := mergeScreen v20 v21 (by simp only [leaves, hu]; omega)
    have v23 := mergeScreen v3 v22 rfl
    have v24 : restrict (endC ((s+8)+11)) .leaf (s+16) = some BinTree.leaf := by
      simp [restrict, endC]
    have v25 := mergeScreen v23 v24 (by simp only [leaves, hu]; omega)
    have v26 := mergeScreen v2 v25 rfl
    have v27 : restrict (endC ((s+8)+11)) .leaf (s+17) = some BinTree.leaf := by
      simp [restrict, endC]
    have v28 := mergeScreen v26 v27 (by simp only [leaves, hu]; omega)
    have v29 := mergeScreen v1 v28 rfl
    rw [v29]
    rfl

theorem end_b_plus : ∀ k, keepLeaves (endB (k+10)) (reroot (keepLeaves maskB (bPlus (k+5)))) = goalEnd
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | s+8 => by
    let u := (mirror (minusTail s))
    have hu : leaves u = s+3 := by
      simp only [u, leaves_eq_size_succ, size_mirror, size_minusTail]
    rw [bPlus_stage_first]
    change (restrict (endB ((s+8)+10)) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf u) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf) BinTree.leaf) BinTree.leaf) (BinTree.node BinTree.leaf (BinTree.node BinTree.leaf (BinTree.node BinTree.leaf BinTree.leaf)))) 0).getD .leaf = goalEnd
    have v1 : restrict (endB ((s+8)+10)) .leaf 0 = some BinTree.leaf := by
      simp [restrict, endB]
    have v2 : restrict (endB ((s+8)+10)) .leaf 1 = some BinTree.leaf := by
      simp [restrict, endB]
    have v3 : restrict (endB ((s+8)+10)) .leaf 2 = some BinTree.leaf := by
      simp [restrict, endB]
    have v4 : restrict (endB ((s+8)+10)) .leaf 3 = none := by
      simp [restrict, endB]
    have v5 : restrict (endB ((s+8)+10)) u 4 = none := by
      apply restrict_none_local
      intro j hlo hhi; rw [hu] at hhi; simp [endB]; omega
    have v6 := mergeScreen v4 v5 rfl
    have v7 : restrict (endB ((s+8)+10)) .leaf (s+7) = none := by
      simp [restrict, endB]
    have v8 := mergeScreen v6 v7 (by simp only [leaves, hu]; omega)
    have v9 := mergeScreen v3 v8 rfl
    have v10 : restrict (endB ((s+8)+10)) .leaf (s+8) = none := by
      simp [restrict, endB]
    have v11 := mergeScreen v9 v10 (by simp only [leaves, hu]; omega)
    have v12 := mergeScreen v2 v11 rfl
    have v13 : restrict (endB ((s+8)+10)) .leaf (s+9) = none := by
      simp [restrict, endB]
    have v14 := mergeScreen v12 v13 (by simp only [leaves, hu]; omega)
    have v15 := mergeScreen v1 v14 rfl
    have v16 : restrict (endB ((s+8)+10)) .leaf (s+10) = none := by
      simp [restrict, endB]
    have v17 := mergeScreen v15 v16 (by simp only [leaves, hu]; omega)
    have v18 : restrict (endB ((s+8)+10)) .leaf (s+11) = none := by
      simp [restrict, endB]
    have v19 := mergeScreen v17 v18 (by simp only [leaves, hu]; omega)
    have v20 : restrict (endB ((s+8)+10)) .leaf (s+12) = none := by
      simp [restrict, endB]
    have v21 := mergeScreen v19 v20 (by simp only [leaves, hu]; omega)
    have v22 : restrict (endB ((s+8)+10)) .leaf (s+13) = some BinTree.leaf := by
      simp [restrict, endB]
    have v23 : restrict (endB ((s+8)+10)) .leaf (s+14) = some BinTree.leaf := by
      simp [restrict, endB]
    have v24 : restrict (endB ((s+8)+10)) .leaf (s+15) = some BinTree.leaf := by
      simp [restrict, endB]
    have v25 : restrict (endB ((s+8)+10)) .leaf (s+16) = some BinTree.leaf := by
      simp [restrict, endB]
    have v26 := mergeScreen v24 v25 rfl
    have v27 := mergeScreen v23 v26 rfl
    have v28 := mergeScreen v22 v27 rfl
    have v29 := mergeScreen v21 v28 (by simp only [leaves, hu]; omega)
    rw [v29]
    rfl

theorem end_c_plus : ∀ k, keepLeaves (endC (k+11)) (reroot (keepLeaves maskC (bPlus (k+5)))) = goalEnd
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | s+8 => by
    let u := (mirror (minusTail s))
    have hu : leaves u = s+3 := by
      simp only [u, leaves_eq_size_succ, size_mirror, size_minusTail]
    rw [cPlus_stage_first]
    change (restrict (endC ((s+8)+11)) (BinTree.node (BinTree.node (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf (BinTree.node (BinTree.node BinTree.leaf u) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf)) BinTree.leaf) BinTree.leaf) (BinTree.node BinTree.leaf (BinTree.node BinTree.leaf (BinTree.node BinTree.leaf BinTree.leaf)))) 0).getD .leaf = goalEnd
    have v1 : restrict (endC ((s+8)+11)) .leaf 0 = none := by
      simp [restrict, endC]
    have v2 : restrict (endC ((s+8)+11)) .leaf 1 = some BinTree.leaf := by
      simp [restrict, endC]
    have v3 : restrict (endC ((s+8)+11)) .leaf 2 = some BinTree.leaf := by
      simp [restrict, endC]
    have v4 : restrict (endC ((s+8)+11)) .leaf 3 = some BinTree.leaf := by
      simp [restrict, endC]
    have v5 : restrict (endC ((s+8)+11)) .leaf 4 = none := by
      simp [restrict, endC]
    have v6 : restrict (endC ((s+8)+11)) u 5 = none := by
      apply restrict_none_local
      intro j hlo hhi; rw [hu] at hhi; simp [endC]; omega
    have v7 := mergeScreen v5 v6 rfl
    have v8 : restrict (endC ((s+8)+11)) .leaf (s+8) = none := by
      simp [restrict, endC]
    have v9 := mergeScreen v7 v8 (by simp only [leaves, hu]; omega)
    have v10 := mergeScreen v4 v9 rfl
    have v11 : restrict (endC ((s+8)+11)) .leaf (s+9) = none := by
      simp [restrict, endC]
    have v12 := mergeScreen v10 v11 (by simp only [leaves, hu]; omega)
    have v13 := mergeScreen v3 v12 rfl
    have v14 : restrict (endC ((s+8)+11)) .leaf (s+10) = none := by
      simp [restrict, endC]
    have v15 := mergeScreen v13 v14 (by simp only [leaves, hu]; omega)
    have v16 := mergeScreen v2 v15 rfl
    have v17 : restrict (endC ((s+8)+11)) .leaf (s+11) = none := by
      simp [restrict, endC]
    have v18 := mergeScreen v16 v17 (by simp only [leaves, hu]; omega)
    have v19 := mergeScreen v1 v18 rfl
    have v20 : restrict (endC ((s+8)+11)) .leaf (s+12) = none := by
      simp [restrict, endC]
    have v21 := mergeScreen v19 v20 (by simp only [leaves, hu]; omega)
    have v22 : restrict (endC ((s+8)+11)) .leaf (s+13) = none := by
      simp [restrict, endC]
    have v23 := mergeScreen v21 v22 (by simp only [leaves, hu]; omega)
    have v24 : restrict (endC ((s+8)+11)) .leaf (s+14) = some BinTree.leaf := by
      simp [restrict, endC]
    have v25 : restrict (endC ((s+8)+11)) .leaf (s+15) = some BinTree.leaf := by
      simp [restrict, endC]
    have v26 : restrict (endC ((s+8)+11)) .leaf (s+16) = some BinTree.leaf := by
      simp [restrict, endC]
    have v27 : restrict (endC ((s+8)+11)) .leaf (s+17) = some BinTree.leaf := by
      simp [restrict, endC]
    have v28 := mergeScreen v26 v27 rfl
    have v29 := mergeScreen v25 v28 rfl
    have v30 := mergeScreen v24 v29 rfl
    have v31 := mergeScreen v23 v30 (by simp only [leaves, hu]; omega)
    rw [v31]
    rfl

end PourninFamily.Edge

end

section

/-! Pournin's four-way recurrence, its strong induction, and the passage
from his two explicit trees to the diameter in the board declaration. -/

namespace A005152Recurrence

open OMA.S_oeis_a005152 A005152Lower A005152Branch PourninFamily.Edge

noncomputable abbrev distanceA (k : ℕ) := rotDist (minus k) (plus k)

abbrev BLocal : Prop := ∀ k : ℕ, Few dropLeft 1 (bMinus (k+5)) (bPlus (k+5)) →
  distanceA k + 9 ≤ rotDist (bMinus (k+5)) (bPlus (k+5))

abbrev CLocal : Prop := ∀ k : ℕ, Few dropLeft 1 (cMinus (k+5)) (bPlus (k+5)) →
  distanceA (k+1) + 7 ≤ rotDist (cMinus (k+5)) (bPlus (k+5))

abbrev SmallCases : Prop := ∀ k : ℕ, k < 6 → 2 * (k+5) - 6 ≤ distanceA k

private theorem dist_symm (x y : BinTree) : rotDist x y = rotDist y x := by
  apply congrArg sInf
  ext k
  exact ⟨Upper.reverseSteps, Upper.reverseSteps⟩

private theorem many_right (k : ℕ) (many : ¬Few dropRight 1 (minus (k+1)) (plus (k+1))) :
    distanceA k + 2 ≤ distanceA (k+1) := by
  simp only [Few, not_forall, not_le] at many
  obtain ⟨c, hc, hits⟩ := many
  obtain ⟨j, hj, tail⟩ := projected_path _ dropRight_step hc
  have bound : rotDist (dropRight (minus (k+1))) (dropRight (plus (k+1))) ≤ j :=
    Nat.sInf_le tail
  rw [distance_after_deletion, dist_symm (plus k) (minus k)] at bound
  unfold distanceA
  omega

private theorem many_left (k : ℕ) (many : ¬Few dropLeft 2 (minus (k+2)) (plus (k+2))) :
    distanceA k + 4 ≤ distanceA (k+2) := by
  simp only [Few, not_forall, not_le] at many
  obtain ⟨c, hc, hits⟩ := many
  obtain ⟨j, hj, tail⟩ := projected_path _ dropLeft_step hc
  have bound := second_deletion_lower k tail
  unfold distanceA
  omega

/-- For each polygon of at least thirteen vertices, one of four strictly
smaller Pournin pairs supplies the sharp increase of twice the size difference. -/
theorem recurrence (B_local_lower : BLocal) (C_local_lower : CLocal) (k : ℕ) :
    distanceA (k+5) + 2 ≤ distanceA (k+6) ∨
    distanceA (k+4) + 4 ≤ distanceA (k+6) ∨
    distanceA k + 12 ≤ distanceA (k+6) ∨
    distanceA (k+1) + 10 ≤ distanceA (k+6) := by
  by_cases r : Few dropRight 1 (minus (k+6)) (plus (k+6))
  · by_cases l : Few dropLeft 2 (minus (k+6)) (plus (k+6))
    · rcases three_flip_branch (k+5) r l with ⟨eq, hf⟩ | ⟨eq, hf⟩
      · right; right; left
        have h := B_local_lower k hf
        change distanceA (k+6) = rotDist (bMinus (k+5)) (bPlus (k+5)) + 3 at eq
        omega
      · right; right; right
        have h := C_local_lower k hf
        change distanceA (k+6) = rotDist (cMinus (k+5)) (bPlus (k+5)) + 3 at eq
        omega
    · exact .inr (.inl (many_left (k+4) l))
  · exact .inl (many_right (k+5) r)

theorem family_lower (B_local_lower : BLocal) (C_local_lower : CLocal) (small : SmallCases)
    (k : ℕ) : 2 * (k + 5) - 6 ≤ distanceA k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 6
    · exact small k hk
    · let j := k - 6
      have hkj : k = j+6 := by dsimp [j]; omega
      have h1 := ih (j+5) (by omega)
      have h2 := ih (j+4) (by omega)
      have h5 := ih (j+1) (by omega)
      have h6 := ih j (by omega)
      have step := recurrence B_local_lower C_local_lower j
      rw [hkj]
      omega

/-- The exact registered equality follows from the six finite seed cases
and the two conditional local deletion estimates. -/
theorem diameter (B_local_lower : BLocal) (C_local_lower : CLocal) (small : SmallCases) :
    ∀ n : ℕ, 11 ≤ n → maxRotDist n = 2*n-6 := by
  intro n hn
  apply le_antisymm (Upper.max_rotation_upper hn)
  let k := n - 5
  have hk : k+5 = n := by dsimp [k]; omega
  have hfamily := family_lower B_local_lower C_local_lower small k
  rw [hk] at hfamily
  apply hfamily.trans
  unfold maxRotDist
  apply le_csSup
  · refine ⟨2*n-6, ?_⟩
    rintro d ⟨x,y,hx,hy,rfl⟩
    exact Upper.rotation_upper hn x y hx hy
  · exact ⟨minus k, plus k, (size_minus k).trans hk, (size_plus k).trans hk, rfl⟩

end A005152Recurrence

end

section

namespace A005152Recurrence

open OMA.S_oeis_a005152 A005152Finite A005152Branch PourninFamily.Edge

/-- A finite path bound is certified by deleting a boundary leaf whose incident
triangle changes, or by checking the possible first rotations. -/
private inductive SeedCert
  | direct
  | peel (turns : ℕ) (child : SeedCert)
  | fork (children : List SeedCert)

private abbrev SeedBound (d : ℕ) (x y : BinTree) : Prop :=
  ∀ {k}, RotSteps k x y → d ≤ k

private theorem firstBound {d : ℕ} {x y : BinTree} (hne : x ≠ y)
    (next : ∀ u ∈ neighbors x, SeedBound d u y) : SeedBound (d+1) x y := by
  intro k p
  cases p with
  | refl => exact (hne rfl).elim
  | step step tail => exact Nat.succ_le_succ (next _ (mem_neighbors step) tail)

private theorem turnSteps (r : ℕ) {x y : BinTree} {k : ℕ} (p : RotSteps k x y) :
    RotSteps k (reroot^[r] x) (reroot^[r] y) := by
  induction r with
  | zero => exact p
  | succ _ ih => simpa only [Function.iterate_succ_apply'] using reroot_steps ih

private theorem peelBound {d r : ℕ} {x y : BinTree}
    (changed : rightLink (reroot^[r] x) ≠ rightLink (reroot^[r] y))
    (next : SeedBound d (dropRight (reroot^[r] x)) (dropRight (reroot^[r] y))) :
    SeedBound (d+1) x y := by
  intro k p
  obtain ⟨j, path, bound⟩ := projected_with_link (turnSteps r p)
  rw [if_neg changed] at bound
  exact (Nat.add_le_add_right (next path) 1).trans bound

/-- The direct leaves of our certificates involve at most four internal nodes. -/
private def shortWalk : ℕ → BinTree → BinTree → Bool
  | 0, _, _ => true
  | d+1, x, y =>
    decide (x ≠ y) && (neighbors x).all (fun u => shortWalk d u y)

private theorem shortWalk_sound (d : ℕ) {x y : BinTree}
    (h : shortWalk d x y = true) : SeedBound d x y := by
  induction d generalizing x with
  | zero => exact fun _ => Nat.zero_le _
  | succ d ih =>
    obtain ⟨hne, hn⟩ := Bool.and_eq_true_iff.mp h
    apply firstBound (of_decide_eq_true hne)
    intro u hu
    exact ih (List.all_eq_true.mp hn u hu)

/-- Both lists must end together. Every possible first move gets its own child. -/
private def checkChildren (test : BinTree → SeedCert → Bool) : List BinTree → List SeedCert → Bool
  | [], [] => true
  | t :: ts, c :: cs => test t c && checkChildren test ts cs
  | _, _ => false

private theorem childChecked (test : BinTree → SeedCert → Bool) {ts : List BinTree}
    {cs : List SeedCert} (h : checkChildren test ts cs = true)
    {u : BinTree} (hu : u ∈ ts) : ∃ c, test u c = true := by
  induction ts generalizing cs with
  | nil => cases hu
  | cons t ts ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨c, hc⟩
      · exact ih hs hu

private def checkSeed : ℕ → BinTree → BinTree → SeedCert → Bool
  | 0, _, _, _ => true
  | d+1, x, y, .direct => shortWalk (d+1) x y
  | d+1, x, y, .peel r c =>
    let a := reroot^[r] x
    let b := reroot^[r] y
    decide (rightLink a ≠ rightLink b) && checkSeed d (dropRight a) (dropRight b) c
  | d+1, x, y, .fork cs =>
    decide (x ≠ y) && checkChildren (fun u c => checkSeed d u y c) (neighbors x) cs

private theorem checkSeed_sound (d : ℕ) (x y : BinTree) (c : SeedCert)
    (h : checkSeed d x y c = true) : SeedBound d x y := by
  induction d generalizing x y c with
  | zero => exact fun _ => Nat.zero_le _
  | succ d ih =>
    cases c with
    | direct => exact shortWalk_sound _ h
    | peel r c =>
      obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp h
      exact peelBound (r := r) (of_decide_eq_true hc) (ih _ _ _ ht)
    | fork cs =>
      obtain ⟨hne, hc⟩ := Bool.and_eq_true_iff.mp h
      apply firstBound (of_decide_eq_true hne)
      intro u hu
      obtain ⟨child, good⟩ := childChecked _ hc hu
      exact ih _ _ child good

private theorem seedDistance {d : ℕ} {x y : BinTree} (c : SeedCert) (sz : x.size = y.size)
    (h : checkSeed d x y c = true) : d ≤ rotDist x y :=
  checkSeed_sound _ _ _ _ h (A005152Bridge.rotDist_realized sz)

private theorem seedA0 : 4 ≤ distanceA 0 :=
  seedDistance (.peel 0 .direct) rfl (by decide +kernel)

private theorem seedA1 : 6 ≤ distanceA 1 :=
  seedDistance (.peel 0 (.peel 2 .direct)) rfl (by decide +kernel)

private theorem seedA2 : 8 ≤ distanceA 2 :=
  seedDistance (.peel 0 (.fork [
    (.peel 0 (.peel 2 .direct)),
    (.peel 0 (.peel 3 .direct)),
    (.peel 0 (.peel 2 .direct)),
    (.peel 0 (.peel 2 .direct)),
    (.peel 2 (.peel 4 .direct))])) rfl (by decide +kernel)

private theorem seedB2 : 7 ≤ rotDist (bMinus 2) (bPlus 2) :=
  seedDistance (.peel 0 (.peel 2 (.peel 1 .direct))) rfl (by decide +kernel)

private theorem seedC2 : 7 ≤ rotDist (cMinus 2) (bPlus 2) :=
  seedDistance (.peel 0 (.peel 2 (.peel 1 .direct))) rfl (by decide +kernel)

private theorem seedB3 : 9 ≤ rotDist (bMinus 3) (bPlus 3) :=
  seedDistance (.peel 0 (.peel 3 (.fork [
    (.peel 0 (.peel 4 .direct)),
    (.peel 5 (.peel 1 .direct)),
    (.peel 0 (.peel 0 .direct)),
    (.peel 0 (.peel 5 .direct)),
    (.peel 0 (.peel 4 .direct))]))) rfl (by decide +kernel)

private theorem seedC3 : 9 ≤ rotDist (cMinus 3) (bPlus 3) :=
  seedDistance (.peel 0 (.peel 0 (.fork [
    (.peel 1 (.peel 2 .direct)),
    (.peel 0 (.peel 3 .direct)),
    (.peel 1 (.peel 2 .direct)),
    (.peel 0 (.peel 5 .direct)),
    (.peel 0 (.peel 5 .direct))]))) rfl (by decide +kernel)

private def lastSeed : SeedCert :=
  (.peel 0 (.peel 3 (.fork [
    (.peel 0 (.fork [
      (.peel 1 (.peel 4 .direct)),
      (.peel 2 (.peel 3 .direct)),
      (.peel 0 (.peel 1 .direct)),
      (.peel 1 (.peel 5 .direct)),
      (.peel 1 (.peel 4 .direct))])),
    (.peel 1 (.fork [
      (.peel 0 (.peel 4 .direct)),
      (.peel 5 (.peel 1 .direct)),
      (.peel 0 (.peel 0 .direct)),
      (.peel 0 (.peel 5 .direct)),
      (.peel 0 (.peel 4 .direct))])),
    (.peel 2 (.fork [
      (.peel 2 (.peel 3 .direct)),
      (.peel 4 (.peel 1 .direct)),
      (.peel 2 (.peel 2 .direct)),
      (.peel 0 (.peel 2 .direct)),
      (.peel 0 (.peel 2 .direct))])),
    (.peel 0 (.fork [
      (.peel 0 (.peel 1 .direct)),
      (.peel 0 (.peel 1 .direct)),
      (.peel 1 (.peel 4 .direct)),
      (.peel 3 (.peel 2 .direct)),
      (.peel 3 (.peel 2 .direct))])),
    (.peel 6 (.fork [
      (.peel 2 (.peel 4 .direct)),
      (.peel 5 (.peel 1 .direct)),
      (.peel 2 (.peel 3 .direct)),
      (.peel 1 (.peel 5 .direct)),
      (.peel 2 (.peel 2 .direct))])),
    (.peel 1 (.fork [
      (.peel 1 (.peel 2 .direct)),
      (.peel 0 (.peel 4 .direct)),
      (.peel 2 (.peel 1 .direct)),
      (.peel 1 (.peel 1 .direct)),
      (.peel 0 (.peel 4 .direct))]))])))

private theorem seedB4 : 11 ≤ rotDist (bMinus 4) (bPlus 4) :=
  seedDistance lastSeed rfl (by decide +kernel)

private theorem seedC4 : 11 ≤ rotDist (cMinus 4) (bPlus 4) :=
  seedDistance lastSeed rfl (by decide +kernel)

/-- For the last three seeds the two deletion branches are already sharp.
When both incidence counts are small, Pournin's three prescribed flips
reduce the remaining bound to one of the finite B or C certificates. -/
private theorem seedStep (k D : ℕ) (one : D ≤ distanceA (k+1) + 2)
    (two : D ≤ distanceA k + 4)
    (b : D ≤ rotDist (bMinus (k+1)) (bPlus (k+1)) + 3)
    (c : D ≤ rotDist (cMinus (k+1)) (bPlus (k+1)) + 3) :
    D ≤ distanceA (k+2) := by
  by_cases r : Few dropRight 1 (minus (k+2)) (plus (k+2))
  · by_cases l : Few dropLeft 2 (minus (k+2)) (plus (k+2))
    · rcases three_flip_branch (k+1) r l with ⟨eq, _⟩ | ⟨eq, _⟩
      · change D ≤ rotDist (minus (k+1+1)) (plus (k+1+1))
        rw [eq]
        exact b
      · change D ≤ rotDist (minus (k+1+1)) (plus (k+1+1))
        rw [eq]
        exact c
    · exact two.trans (many_left k l)
  · exact one.trans (many_right (k+1) r)

theorem smallCases : SmallCases := by
  have h3 : 10 ≤ distanceA 3 :=
    seedStep 1 10 (Nat.add_le_add_right seedA2 2) (Nat.add_le_add_right seedA1 4)
      (Nat.add_le_add_right seedB2 3) (Nat.add_le_add_right seedC2 3)
  have h4 : 12 ≤ distanceA 4 :=
    seedStep 2 12 (Nat.add_le_add_right h3 2) (Nat.add_le_add_right seedA2 4)
      (Nat.add_le_add_right seedB3 3) (Nat.add_le_add_right seedC3 3)
  have h5 : 14 ≤ distanceA 5 :=
    seedStep 3 14 (Nat.add_le_add_right h4 2) (Nat.add_le_add_right h3 4)
      (Nat.add_le_add_right seedB4 3) (Nat.add_le_add_right seedC4 3)
  intro k hk
  interval_cases k
  · exact seedA0
  · exact seedA1
  · exact seedA2
  · exact h3
  · exact h4
  · exact h5

end A005152Recurrence

end

section

namespace A005152Final

open OMA.S_oeis_a005152 A005152Lower A005152Masks A005152Stages
open A005152Gap A005152Recurrence PourninFamily.Edge


theorem lowerB : BLocal := by
  intro k few
  let x := bMinus (k+5)
  let y := bPlus (k+5)
  let mask := maskB
  let q := k+10
  have sz : x.size = y.size := by
    simp only [x, y, size_bMinus, size_bPlus]
  have hx : leaves x = k+11 := by simp [x, leaves_eq_size_succ, size_bMinus]
  have proj : keepLeaves watch = dropLeft := funext keep_dropLeft
  have initial := firstB sz hx (by rw [proj]; exact few)
    (screen_b_minus k) (screen_b_plus k)
  have ds := projected_sizes mask sz
  let u := reroot (keepLeaves mask x)
  let v := reroot (keepLeaves mask y)
  have su : u.size = v.size := by simpa only [u, v, reroot_size] using ds
  have hu : leaves u = q-1 := by
    change leaves (reroot (keepLeaves maskB (bMinus (k+5)))) = (k+10)-1
    rw [b_phase2_size]; omega
  have hv : leaves v = q-1 := by rwa [leaves_eq_size_succ v, ← su, ← leaves_eq_size_succ u]
  have hq : 9 ≤ q := by dsimp [q]; omega
  have compat := compatible_endB q hq
  rw [←hu] at compat
  have finalBound := lastStage q (endB q) su compat (end_b_minus k) (end_b_plus k)
  rw [keep_cutEnd_dropRight3 q u (by omega) hu, keep_cutEnd_dropRight3 q v (by omega) hv] at finalBound
  change rotDist (afterThree (keepLeaves maskB (bMinus (k+5))))
    (afterThree (keepLeaves maskB (bPlus (k+5)))) + 5 ≤ rotDist u v at finalBound
  rw [b_minus_projected, b_plus_projected] at finalBound
  have rotate : rotDist u v ≤ rotDist (keepLeaves maskB x) (keepLeaves maskB y) :=
    reroot_distance ds
  change rotDist (keepLeaves maskB x) (keepLeaves maskB y) + 4 ≤ rotDist x y at initial
  change rotDist (minus k) (plus k) + 9 ≤ rotDist x y
  omega


theorem lowerC : CLocal := by
  intro k few
  let x := cMinus (k+5)
  let y := bPlus (k+5)
  let mask := maskC
  let q := k+11
  have sz : x.size = y.size := by
    simp only [x, y, size_cMinus, size_bPlus]
  have hx : leaves x = k+11 := by simp [x, leaves_eq_size_succ, size_cMinus]
  have proj : keepLeaves watch = dropLeft := funext keep_dropLeft
  have initial := firstC sz hx (by rw [proj]; exact few)
    (screen_c_minus k) (screen_c_plus k)
  have ds := projected_sizes mask sz
  let u := reroot (keepLeaves mask x)
  let v := reroot (keepLeaves mask y)
  have su : u.size = v.size := by simpa only [u, v, reroot_size] using ds
  have hu : leaves u = q-1 := by
    change leaves (reroot (keepLeaves maskC (cMinus (k+5)))) = (k+11)-1
    rw [c_phase2_size]; omega
  have hv : leaves v = q-1 := by rwa [leaves_eq_size_succ v, ← su, ← leaves_eq_size_succ u]
  have hq : 9 ≤ q := by dsimp [q]; omega
  have compat := compatible_endC q hq
  rw [←hu] at compat
  have finalBound := lastStage q (endC q) su compat (end_c_minus k) (end_c_plus k)
  rw [keep_cutEnd_dropRight3 q u (by omega) hu, keep_cutEnd_dropRight3 q v (by omega) hv] at finalBound
  change rotDist (afterThree (keepLeaves maskC (cMinus (k+5))))
    (afterThree (keepLeaves maskC (bPlus (k+5)))) + 5 ≤ rotDist u v at finalBound
  rw [c_minus_projected, c_plus_projected] at finalBound
  rw [distance_mirror, flip_distance_symm (plus (k+1))] at finalBound
  have rotate : rotDist u v ≤ rotDist (keepLeaves maskC x) (keepLeaves maskC y) :=
    reroot_distance ds
  change rotDist (keepLeaves maskC x) (keepLeaves maskC y) + 2 ≤ rotDist x y at initial
  change rotDist (minus (k+1)) (plus (k+1)) + 7 ≤ rotDist x y
  omega

end A005152Final

theorem OMA.solution : type_of% @OMA.S_oeis_a005152.main :=
  A005152Recurrence.diameter A005152Final.lowerB A005152Final.lowerC A005152Recurrence.smallCases

end
