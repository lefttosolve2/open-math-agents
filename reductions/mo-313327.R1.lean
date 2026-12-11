import OMAStatements.S_mo_313327

namespace OMA.R_mo_313327_R1

open OMA.S_mo_313327
open Turing

/-- The order comparisons for an intersecting horizontal and vertical pair. -/
private def orderAdj {α : Type} [LE α] (x y x' y' : α) (d d' : Direction) : Prop :=
  match d, d' with
  | .right, .up => x ≤ x' ∧ y' ≤ y
  | .left, .up => x' ≤ x ∧ y' ≤ y
  | .up, .right => x' ≤ x ∧ y ≤ y'
  | .up, .left => x ≤ x' ∧ y ≤ y'
  | _, _ => False

private theorem ray_intersection {x y x' y' : ℝ} (hx : x ≠ x') (hy : y ≠ y')
    (d d' : Direction) :
    (ray x y d ∩ ray x' y' d').Nonempty ↔ orderAdj x y x' y' d d' := by
  cases d <;> cases d' <;>
    simp [ray, orderAdj, Set.Nonempty, Prod.exists, hx, hy, and_assoc, and_left_comm, and_comm]

private theorem coordinate_ranks {n : ℕ} (v : Fin n → ℝ) (hv : Function.Injective v) :
    ∃ r : Equiv.Perm (Fin n), ∀ i j, r i ≤ r j ↔ v i ≤ v j := by
  classical
  let S := Finset.univ.image v
  have hS : S.card = n := by simp [S, Finset.card_image_of_injective _ hv]
  let u (i : Fin n) : S := ⟨v i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hu : Function.Bijective u := by
    constructor
    · intro i j hij
      exact hv (congrArg Subtype.val hij)
    · intro a
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
      exact ⟨i, Subtype.ext hi⟩
  let e := S.orderIsoOfFin hS
  refine ⟨(Equiv.ofBijective u hu).trans e.symm.toEquiv, fun i j => ?_⟩
  change e.symm (u i) ≤ e.symm (u j) ↔ u i ≤ u j
  exact e.symm.map_rel_iff

/-- A finite certificate uses only the ranks of anchors in the two coordinate orders. -/
private def orderRepresentation {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : Equiv.Perm (Fin n)) (d : Fin n → Direction) : Prop :=
  ∀ i j, i ≠ j → (G.Adj i j ↔ orderAdj (x i) (y i) (x j) (y j) (d i) (d j))

private theorem representation_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    ThreeDirectional G ↔ ∃ x y d, orderRepresentation G x y d := by
  constructor
  · rintro ⟨x, y, d, hx, hy, hadj⟩
    obtain ⟨rx, hrx⟩ := coordinate_ranks x hx
    obtain ⟨ry, hry⟩ := coordinate_ranks y hy
    refine ⟨rx, ry, d, fun i j hij => (hadj i j hij).trans ?_⟩
    rw [ray_intersection (fun h => hij (hx h)) (fun h => hij (hy h))]
    cases d i <;> cases d j <;> simp [orderAdj, hrx, hry]
  · rintro ⟨x, y, d, h⟩
    let X (i : Fin n) : ℝ := (x i).val
    let Y (i : Fin n) : ℝ := (y i).val
    have hx : Function.Injective X := by
      intro i j he
      exact x.injective (Fin.ext (by exact_mod_cast (show ((x i).val : ℝ) = (x j).val from he)))
    have hy : Function.Injective Y := by
      intro i j he
      exact y.injective (Fin.ext (by exact_mod_cast (show ((y i).val : ℝ) = (y j).val from he)))
    refine ⟨X, Y, d, hx, hy, fun i j hij => (h i j hij).trans ?_⟩
    rw [ray_intersection (fun he => hij (hx he)) (fun he => hij (hy he))]
    cases d i <;> cases d j <;> simp only [orderAdj, X, Y, Fin.le_def, Nat.cast_le]

private def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

private def directionNumber : Direction → ℕ
  | .right => 0
  | .left => 1
  | .up => 2

private def encodeOrders {n : ℕ} (x y : Equiv.Perm (Fin n)) (d : Fin n → Direction) : List Bool :=
  unary n ++ (List.finRange n).flatMap (fun i =>
    unary (x i).val ++ unary (y i).val ++ unary (directionNumber (d i)))

/-- Certificates contain one rank in each coordinate order and a direction for
each vertex. The graph is given by its original row-major adjacency matrix. -/
private def ValidOrders (input witness : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (x y : Equiv.Perm (Fin n)) (d : Fin n → Direction),
    encodeGraph G = input ∧ encodeOrders x y d = witness ∧ orderRepresentation G x y d

private theorem recognition_iff_exists_orders (input : List Bool) :
    Recognition input ↔ ∃ witness, ValidOrders input witness := by
  constructor
  · rintro ⟨n, G, hinput, hG⟩
    obtain ⟨x, y, d, h⟩ := (representation_iff G).mp hG
    exact ⟨encodeOrders x y d, n, G, x, y, d, hinput, rfl, h⟩
  · rintro ⟨_, n, G, x, y, d, hinput, _, h⟩
    exact ⟨n, G, hinput, (representation_iff G).mpr ⟨x, y, d, h⟩⟩

private def packet (input witness : List Bool) : List Bool := unary input.length ++ input ++ witness

private def polyBits {β : Type} (encode : β → List Bool) (f : List Bool → β) : Prop :=
  ∃ M : TM2ComputableInPolyTime id encode f, ∀ s, Finite (M.tm.Γ s)

/-- A polynomial search chooses a correct order certificate whenever one exists,
passing the original input on to the verifier. -/
def H1 : Prop :=
  ∃ find : List Bool → List Bool, polyBits id find ∧ ∀ input,
    ∃ witness, find input = packet input witness ∧
      ((∃ w, ValidOrders input w) → ValidOrders input witness)

/-- A polynomial verifier checks the adjacency comparisons in a certificate. -/
def H2 : Prop :=
  ∃ verify : List Bool → Bool, polyBits (fun b => [b]) verify ∧ ∀ input witness,
    verify (packet input witness) = true ↔ ValidOrders input witness

/-- Closure under sequential execution, in the finite-stack-alphabet model. -/
def H3 : Prop :=
  ∀ (f : List Bool → List Bool) (g : List Bool → Bool), polyBits id f →
    polyBits (fun b => [b]) g → polyBits (fun b => [b]) (g ∘ f)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_313327.main := by
  rintro ⟨find, findTime, hFind⟩ ⟨verify, verifyTime, hVerify⟩ compose
  refine ⟨verify ∘ find, compose find verify findTime verifyTime, fun input => ?_⟩
  obtain ⟨witness, result, complete⟩ := hFind input
  change verify (find input) = true ↔ Recognition input
  rw [result, hVerify, recognition_iff_exists_orders]
  exact ⟨fun h => ⟨witness, h⟩, complete⟩

end OMA.R_mo_313327_R1
