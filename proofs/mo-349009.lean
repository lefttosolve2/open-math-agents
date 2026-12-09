import OMAStatements.S_mo_349009

namespace OMA.P_mo_349009
open OMA.S_mo_349009

private lemma sumFin_zero : {n : Nat} → (f : Fin n → Int) → (∀ i, f i = 0) → sumFin f = 0
  | 0, _, _ => rfl
  | _ + 1, f, h => by
    simp [sumFin, h 0, sumFin_zero (fun i => f i.succ) (fun i => h i.succ)]

private lemma sumFin_add : {n : Nat} → (f g : Fin n → Int) →
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    have ih := sumFin_add (fun i => f i.succ) (fun i => g i.succ)
    simp only [sumFin]
    omega

private lemma sumFin_mul_left : {n : Nat} → (c : Int) → (f : Fin n → Int) →
    sumFin (fun i => c * f i) = c * sumFin f
  | 0, _, _ => by simp [sumFin]
  | _ + 1, c, f => by
    have ih := sumFin_mul_left c (fun i => f i.succ)
    simp only [sumFin, Int.mul_add, ih]

private lemma sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  have h1 : (fun i => f i * c) = (fun i => c * f i) := funext (fun i => Int.mul_comm (f i) c)
  rw [h1, sumFin_mul_left, Int.mul_comm]

private lemma sumFin_comm : {n m : Nat} → (f : Fin n → Fin m → Int) →
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j))
  | 0, m, f => by
    simp only [sumFin]
    exact (sumFin_zero (fun _ => 0) (fun _ => rfl)).symm
  | _ + 1, m, f => by
    have ih := sumFin_comm (fun i => f i.succ)
    simp only [sumFin, ih]
    exact (sumFin_add (fun j => f 0 j) (fun j => sumFin (fun i => f i.succ j))).symm

private lemma sumFin_single : {n : Nat} → (k : Fin n) → (f : Fin n → Int) →
    (∀ i, i ≠ k → f i = 0) → sumFin f = f k
  | 0, k, _, _ => k.elim0
  | _ + 1, ⟨0, _⟩, f, h => by
    have hrest : sumFin (fun i => f i.succ) = 0 :=
      sumFin_zero _ (fun i => h i.succ (Fin.succ_ne_zero i))
    simp only [sumFin, hrest, Int.add_zero]
    rfl
  | _ + 1, ⟨k + 1, hk⟩, f, h => by
    have h0 : f 0 = 0 := h 0 (fun hEq => Nat.noConfusion (congrArg Fin.val hEq))
    have ih := sumFin_single ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ) (fun i hi =>
      h i.succ (fun hEq => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val hEq)))))
    simp only [sumFin, h0, Int.zero_add]
    exact ih

private lemma dot_comm {n : Nat} (u v : Vec n) : dot u v = dot v u := by
  simp only [dot]
  have h : (fun i => u i * v i) = (fun i => v i * u i) := funext (fun i => Int.mul_comm (u i) (v i))
  rw [h]

private lemma dot_linComb_left {n m : Nat} (c : Fin m → Int) (B : Fin m → Vec n) (v : Vec n) :
    dot (linComb c B) v = sumFin (fun i => c i * dot (B i) v) := by
  simp only [dot, linComb]
  have h1 : (fun j => sumFin (fun i => c i * B i j) * v j) =
      (fun j => sumFin (fun i => c i * (B i j * v j))) := by
    funext j
    rw [← sumFin_mul_right (fun i => c i * B i j) (v j)]
    congr 1
    funext i
    exact Int.mul_assoc (c i) (B i j) (v j)
  rw [h1, ← sumFin_comm]
  congr 1
  funext i
  exact sumFin_mul_left (c i) (fun j => B i j * v j)

private lemma dot_linComb_right {n m : Nat} (u : Vec n) (c : Fin m → Int) (B : Fin m → Vec n) :
    dot u (linComb c B) = sumFin (fun i => c i * dot u (B i)) := by
  rw [dot_comm, dot_linComb_left]
  congr 1
  funext i
  rw [dot_comm]

private lemma dot_stdBasis_left {n : Nat} (k : Fin n) (x : Vec n) : dot (stdBasis k) x = x k := by
  simp only [dot, stdBasis]
  rw [sumFin_single k (fun i => (if k = i then (1 : Int) else 0) * x i)]
  · simp
  · intro i hi
    have hki : k ≠ i := fun h => hi h.symm
    simp [hki]

private lemma int_eq_one_of_mul_eq_one {a b : Int} (hb : 0 < b) (hab : a * b = 1) : b = 1 := by
  have ha : 0 < a := by
    cases Int.lt_trichotomy a 0 with
    | inl hn =>
      have hneg : a * b < 0 := Int.mul_neg_of_neg_of_pos hn hb
      omega
    | inr h0p =>
      cases h0p with
      | inl hz => subst hz; simp at hab
      | inr hp => exact hp
  by_contra hne
  have hb2 : 2 ≤ b := by omega
  have h1 : 1 * 2 ≤ a * b := Int.mul_le_mul (by omega) hb2 (by omega) (by omega)
  omega

private lemma dual_diag_eq_one_aux {n : Nat} (U V : Fin n → Vec n)
    (hU : IsZBasis U) (hV : ∀ j, IsPrimitive (V j)) (hPair : DualEdgeConormalPair U V) :
    ∀ j, dot (U j) (V j) = 1 := by
  intro j
  let ⟨w, hw⟩ := hV j
  let ⟨c, hc, _⟩ := hU w
  have hdot : dot (linComb c U) (V j) = 1 := by
    rw [hc, dot_comm, hw]
  rw [dot_linComb_left] at hdot
  rw [sumFin_single j (fun i => c i * dot (U i) (V j))] at hdot
  · exact int_eq_one_of_mul_eq_one (hPair.2 j) hdot
  · intro i hi
    simp [hPair.1 i j hi]

private lemma isZBasis_dual_aux {n : Nat} (U V : Fin n → Vec n)
    (hU : IsZBasis U) (hDiag : ∀ i, dot (U i) (V i) = 1)
    (hOff : ∀ i j, i ≠ j → dot (U i) (V j) = 0) :
    IsZBasis V := by
  intro x
  refine ⟨fun i => dot (U i) x, ?_, ?_⟩
  · funext k
    let ⟨a, ha, _⟩ := hU (stdBasis k)
    have haV : ∀ j, a j = V j k := by
      intro j
      have h1 : dot (linComb a U) (V j) = dot (stdBasis k) (V j) := congrArg (fun z => dot z (V j)) ha
      rw [dot_linComb_left, dot_stdBasis_left] at h1
      rw [sumFin_single j (fun i => a i * dot (U i) (V j))] at h1
      · simpa [hDiag j] using h1
      · intro i hi
        simp [hOff i j hi]
    have hstd : linComb (fun i => V i k) U = stdBasis k := by
      have hfun : (fun i => V i k) = a := funext (fun i => (haV i).symm)
      rw [hfun, ha]
    have hx : x k = dot (stdBasis k) x := (dot_stdBasis_left k x).symm
    rw [hx, ← hstd, dot_linComb_left]
    simp only [linComb]
    congr 1
    funext i
    exact Int.mul_comm (dot (U i) x) (V i k)
  · intro c' hc'
    funext i
    have h1 : dot (U i) (linComb c' V) = dot (U i) x := congrArg (dot (U i)) hc'
    rw [dot_linComb_right] at h1
    rw [sumFin_single i (fun j => c' j * dot (U i) (V j))] at h1
    · simpa [hDiag i] using h1
    · intro j hj
      simp [hOff i j (fun h => hj h.symm)]

private lemma dual_symm {n : Nat} {U V : Fin n → Vec n} (h : DualEdgeConormalPair U V) :
    DualEdgeConormalPair V U :=
  ⟨fun i j hij => by rw [dot_comm]; exact h.1 j i hij.symm,
   fun i => by rw [dot_comm]; exact h.2 i⟩

lemma part1 {n : Nat} (U V : Fin n → Vec n)
    (hU : IsZBasis U) (hV : ∀ j, IsPrimitive (V j)) (hPair : DualEdgeConormalPair U V) :
    (∀ i, dot (U i) (V i) = 1) ∧ IsZBasis V ∧
      (∀ {k : Nat} (f : Fin k → Fin n),
        (∀ a b, f a = f b → a = b) → ExtendsToZBasis (fun a => V (f a))) := by
  have hDiag := dual_diag_eq_one_aux U V hU hV hPair
  have hZV := isZBasis_dual_aux U V hU hDiag hPair.1
  exact ⟨hDiag, hZV, fun f hf => ⟨f, V, hf, hZV, fun _ => rfl⟩⟩

lemma part2 {n : Nat} (U V : Fin n → Vec n)
    (hV : IsZBasis V) (hU : ∀ i, IsPrimitive (U i)) (hPair : DualEdgeConormalPair U V) :
    (∀ i, dot (U i) (V i) = 1) ∧ IsZBasis U := by
  have h1 := part1 V U hV hU (dual_symm hPair)
  exact ⟨fun i => by rw [dot_comm]; exact h1.1 i, h1.2.1⟩

private lemma witness_isZBasisU : IsZBasis witnessU := by
  intro x
  let c : Fin 2 → Int := fun i => if i.val = 0 then x 0 else x 1 - x 0
  refine ⟨c, ?_, ?_⟩
  · funext j
    match j with
    | ⟨0, _⟩ => simp [c, linComb, sumFin, witnessU]
    | ⟨1, _⟩ => simp [c, linComb, sumFin, witnessU]; omega
  · intro c' hc'
    have h0 : linComb c' witnessU 0 = x 0 := congrFun hc' 0
    have h1 : linComb c' witnessU 1 = x 1 := congrFun hc' 1
    simp [linComb, sumFin, witnessU] at h0 h1
    funext i
    match i with
    | ⟨0, _⟩ => change c' 0 = c 0; simp [c]; omega
    | ⟨1, _⟩ => change c' 1 = c 1; simp [c]; omega

private lemma witness_dual : DualEdgeConormalPair witnessU witnessV := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
    | ⟨0, _⟩, ⟨1, _⟩ => simp [dot, sumFin, witnessU, witnessV]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [dot, sumFin, witnessU, witnessV]
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
  · intro i
    match i with
    | ⟨0, _⟩ => simp [dot, sumFin, witnessU, witnessV]
    | ⟨1, _⟩ => simp [dot, sumFin, witnessU, witnessV]

private lemma witness_primU : ∀ i, IsPrimitive (witnessU i)
  | ⟨0, _⟩ => ⟨witnessV 0, by simp [dot, sumFin, witnessU, witnessV]⟩
  | ⟨1, _⟩ => ⟨witnessV 1, by simp [dot, sumFin, witnessU, witnessV]⟩

private lemma witness_primV : ∀ j, IsPrimitive (witnessV j)
  | ⟨0, _⟩ => ⟨witnessU 0, by simp [dot, sumFin, witnessU, witnessV]⟩
  | ⟨1, _⟩ => ⟨witnessU 1, by simp [dot, sumFin, witnessU, witnessV]⟩

lemma witness_ok :
    IsZBasis witnessU ∧ IsZBasis witnessV ∧ DualEdgeConormalPair witnessU witnessV ∧
      (∀ i, IsPrimitive (witnessU i)) ∧ (∀ j, IsPrimitive (witnessV j)) := by
  have h1 := part1 witnessU witnessV witness_isZBasisU witness_primV witness_dual
  exact ⟨witness_isZBasisU, h1.2.1, witness_dual, witness_primU, witness_primV⟩

end OMA.P_mo_349009

open OMA.S_mo_349009 OMA.P_mo_349009 in
theorem OMA.solution : type_of% @OMA.S_mo_349009.main :=
  ⟨part1, part2, witness_ok⟩
