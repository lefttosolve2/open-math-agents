import OMAStatements.S_oeis_a284230

open OMA.S_oeis_a284230 SimpleGraph
open scoped Sym2

private def pathEdge (k : ℕ) (i : Fin k) : (pathGraph (k + 1)).edgeSet :=
  ⟨s(i.castSucc, i.succ), (mem_edgeSet (G := pathGraph (k+1))).mpr (pathGraph_adj.mpr (Or.inl rfl))⟩

private theorem pathTree (k : ℕ) : (pathGraph (k + 1)).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨pathGraph_connected k, ?_⟩
  have h : Function.Bijective (pathEdge k) := by
    constructor
    · intro i j h
      have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
      change (i.castSucc = j.castSucc ∧ i.succ = j.succ) ∨
        (i.castSucc = j.succ ∧ i.succ = j.castSucc) at he
      rcases he with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
      · exact Fin.ext (congrArg (Fin.val : Fin (k+1) → ℕ) h₁)
      · have e₁ := congrArg Fin.val h₁
        have e₂ := congrArg Fin.val h₂
        simp only [Fin.val_castSucc, Fin.val_succ] at e₁ e₂
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        rcases pathGraph_adj.mp ((mem_edgeSet (G := pathGraph (k+1))).mp he) with huv | hvu
        · let i : Fin k := ⟨u.val, by have := v.isLt; omega⟩
          have h₁ : i.castSucc = u := Fin.ext rfl
          have h₂ : i.succ = v := Fin.ext huv
          exact ⟨i, Subtype.ext (by simp only [pathEdge, h₁, h₂])⟩
        · let i : Fin k := ⟨v.val, by have := u.isLt; omega⟩
          have h₁ : i.castSucc = v := Fin.ext rfl
          have h₂ : i.succ = u := Fin.ext hvu
          exact ⟨i, Subtype.ext (by simpa only [pathEdge, h₁, h₂] using
            (Sym2.eq_swap (a := v) (b := u)))⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ h)]
  simp

private instance (k : ℕ) (x z : Fin (k + 1)) : Subsingleton (Segment k x z) :=
  isAcyclic_iff_subsingleton_path.mp (pathTree k).isAcyclic x z

private instance (k : ℕ) (x z : Fin (k + 1)) : Nonempty (Segment k x z) := by
  obtain ⟨p, hp⟩ := (pathGraph_connected k).exists_isPath x z
  exact ⟨⟨p, hp⟩⟩

private def axialWest (k : ℕ) : Fin (k / 2 + 1) ≃ {x : Fin (k+1) // x.val ≤ k-x.val} where
  toFun i := ⟨⟨i.val, by have := i.isLt; omega⟩, by have := i.isLt; dsimp; omega⟩
  invFun x := ⟨x.val.val, by have := x.property; have := x.val.isLt; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def axialEast (k : ℕ) :
    {x : Fin (k+1) // x.val ≤ k-x.val} ≃ {x : Fin (k+1) // k-x.val ≤ x.val} where
  toFun x := ⟨⟨k - x.val.val, by omega⟩, by have := x.property; dsimp; omega⟩
  invFun x := ⟨⟨k - x.val.val, by omega⟩, by have := x.property; dsimp; omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have := x.val.isLt
    dsimp
    omega
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have := x.val.isLt
    dsimp
    omega

private theorem axialCard (k : ℕ) : Nat.card (Axial k) = 2 * (k / 2 + 1) := by
  unfold Axial
  rw [Nat.card_sum, ← Nat.card_congr (axialEast k), ← Nat.card_congr (axialWest k)]
  simp [two_mul]

private instance (k : ℕ) : Finite (Axial k) := by
  unfold Axial
  infer_instance

private instance walkFinite (k : ℕ) (z : Fin (k+1)) : Finite (WalkTo k z) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [WalkTo]
    infer_instance
  | one =>
    simp only [WalkTo]
    infer_instance
  | more k ih ih' =>
    rw [WalkTo]
    let (x : Fin (k+1)) := ih x
    let (x : Fin (k+2)) := ih' x
    infer_instance

private theorem sigmaCard {α : Type*} {β : α → Type*} [Finite α]
    [∀ x, Finite (β x)] (b : ℕ) (h : ∀ x, Nat.card (β x) = b) :
    Nat.card (Sigma β) = Nat.card α * b := by
  classical
  let := Fintype.ofFinite α
  rw [Nat.card_sigma]
  simp [h, Nat.card_eq_fintype_card]

private theorem layerCard {α : Type*} [Finite α] {β : α → Type*}
    [∀ x, Finite (β x)] {k : ℕ} (f : α → Fin (k+1)) (z : Fin (k+1))
    (b : ℕ) (h : ∀ x, Nat.card (β x) = b) :
    Nat.card ((x : α) × (β x × Segment k (f x) z)) = Nat.card α * b :=
  sigmaCard b (fun x => by
    simp only [Nat.card_prod, Nat.card_unique (α := Segment k (f x) z), mul_one, h x])

private theorem walkCard (k : ℕ) (z : Fin (k+1)) :
    Nat.card (WalkTo k z) = Nat.card (WalkTo k (Fin.last k)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [WalkTo, Nat.card_unique]
  | one =>
    have h (z : Fin 2) : Nat.card (WalkTo 1 z) = Nat.card (Axial 0) * 1 := by
      rw [WalkTo]
      exact layerCard landing z 1 (fun _ => by rw [WalkTo]; exact Nat.card_unique)
    rw [h z, h (Fin.last 1)]
  | more k ih ih' =>
    have h (z : Fin (k+3)) : Nat.card (WalkTo (k+2) z) =
        Nat.card (Axial (k+1)) * Nat.card (WalkTo (k+1) (Fin.last (k+1))) +
        Nat.card (Fin (k+1)) * Nat.card (WalkTo k (Fin.last k)) := by
      rw [WalkTo, Nat.card_sum,
        layerCard landing z _ (fun d => ih' (departure d)),
        layerCard (fun x : Fin (k+1) => x.succ.castSucc) z _ ih]
    rw [h z, h (Fin.last (k+2))]

private theorem recurrence (k : ℕ) :
    a (k+2) = (2 * ((k+1)/2+1) : ℕ) * a (k+1) + (k+1 : ℕ) * a k := by
  unfold a
  rw [WalkTo, Nat.card_sum,
    layerCard landing (Fin.last (k+2)) _ (fun d => walkCard (k+1) (departure d)),
    layerCard (fun x : Fin (k+1) => x.succ.castSucc) (Fin.last (k+2)) _ (walkCard k),
    axialCard, Nat.card_fin]
  push_cast
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a284230.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  change a (k+4) - a (k+3) + (-((k : ℤ)+4)^2 - ((k : ℤ)+4) + 3) * a (k+2) +
    (-((k : ℤ)+4) + 2) * a (k+1) + ((k : ℤ)+4-2) * ((k : ℤ)+4-3) * a k = 0
  have h₀ := recurrence k
  have h₁ := recurrence (k+1)
  have h₂ := recurrence (k+2)
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have c₀ : 2 * ((k+1)/2+1) = k+2 := by omega
    have c₁ : 2 * ((k+1+1)/2+1) = k+4 := by omega
    have c₂ : 2 * ((k+2+1)/2+1) = k+4 := by omega
    rw [c₀] at h₀
    rw [c₁] at h₁
    rw [c₂] at h₂
    push_cast at h₀ h₁ h₂
    linear_combination h₂ + ((k : ℤ)+3) * h₁ - ((k : ℤ)+2) * h₀
  · have c₀ : 2 * ((k+1)/2+1) = k+3 := by omega
    have c₁ : 2 * ((k+1+1)/2+1) = k+3 := by omega
    have c₂ : 2 * ((k+2+1)/2+1) = k+5 := by omega
    rw [c₀] at h₀
    rw [c₁] at h₁
    rw [c₂] at h₂
    push_cast at h₀ h₁ h₂
    linear_combination h₂ + ((k : ℤ)+4) * h₁ - ((k : ℤ)+2) * h₀
