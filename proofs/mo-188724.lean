import OMAStatements.S_mo_188724

open OMA.S_mo_188724
namespace OMA.X_mo_188724
variable {n : ℕ} {r : Fin n → ℕ}
private abbrev J (r : Fin n → ℕ) := Joint n r
private abbrev P (r : Fin n → ℕ) := Option (Σ i, Fin (r i))

private def cell (r : Fin n → ℕ) : P r → J r
  | none => fun _ => 0
  | some ⟨i,a⟩ => Function.update (fun j : Fin n => (0 : Fin (r j + 1))) i a.succ

private theorem locate (k : P r) {i : Fin n} {a : Fin (r i)} (h : cell r k i = a.succ) :
    k = some ⟨i,a⟩ := by
  classical
  rcases k with _ | ⟨j,b⟩
  · exact False.elim (a.succ_ne_zero h.symm)
  · by_cases hj : i = j
    · subst j
      simpa [cell] using congrArg (fun z : Fin (r i) => (some ⟨i,z⟩ : P r)) (Fin.succ_injective _ (by simpa [cell] using h))
    · simp [cell,Function.update_of_ne hj] at h
      exact False.elim (a.succ_ne_zero h.symm)

private theorem cellInj : Function.Injective (cell r) := by
  intro k l he
  cases k with
  | none =>
    cases l with
    | none => rfl
    | some s =>
      rcases s with ⟨i,a⟩
      have h := congrFun he i
      simp [cell] at h
      exact False.elim (a.succ_ne_zero h.symm)
  | some s =>
    rcases s with ⟨i,a⟩
    exact (locate l (by rw [← he]; simp [cell])).symm

private def mass : (J r → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
private noncomputable def mlin (i : Fin n) (a : Fin (r i + 1)) : (J r → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, if j i = a then LinearMap.proj j else 0

private theorem total (f : J r → ℝ) : mass f = ∑ j, f j := by simp [mass]
private theorem component (i : Fin n) (a : Fin (r i + 1)) (f : J r → ℝ) :
    mlin i a f = marginal f i a := by
  classical
  simp only [mlin,LinearMap.sum_apply,marginal]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j i = a <;> simp [h]
private theorem sumMarg (p : J r → ℝ) (i : Fin n) : ∑ a, marginal p i a = mass p := by
  classical
  rw [total]
  unfold marginal
  rw [Finset.sum_comm]
  simp

private def joint (w : ∀ i, Fin (r i + 1) → ℝ) (x : J r) := ∏ i, w i (x i)

private theorem jMass {w : ∀ i, Fin (r i+1) → ℝ} (hw : ∀ i, ∑ a, w i a = 1) :
    mass (joint w) = 1 := by
  simp [total,joint,← Fintype.prod_sum,hw]
private theorem jMarg {w : ∀ i, Fin (r i+1) → ℝ} (hw : ∀ i, ∑ a, w i a = 1)
    (i : Fin n) (a : Fin (r i+1)) : marginal (joint w) i a = w i a := by
  classical
  let v := Function.update w i (fun b => if b=a then w i b else 0)
  have hv (x : J r) : (∏ j, v j (x j)) = if x i = a then joint w x else 0 := by
    by_cases h : x i = a
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro j _
      by_cases he : j = i
      · subst j; simp [v,h]
      · simp [v,Function.update_of_ne he]
    · rw [if_neg h]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [v,h]
  simp only [marginal,← hv,← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [v]
  · intro j _ he
    simpa [v,Function.update_of_ne he] using hw j
  · simp

private noncomputable def holes (r : Fin n → ℕ) : Finset (J r) :=
  (Finset.univ.image (cell r))ᶜ

private theorem pivots {v : J r → ℝ} (hm : mass v = 0)
    (hv : ∀ i (a : Fin (r i)), marginal v i a.succ = 0)
    (hz : ∀ x ∈ holes r, v x = 0) : v = 0 := by
  classical
  have outer (x : J r) (h : ∀ k, cell r k ≠ x) : v x = 0 :=
    hz x (by simpa [holes] using h)
  have single (i : Fin n) (a : Fin (r i)) : v (cell r (some ⟨i,a⟩)) = 0 := by
    have he : marginal v i a.succ = v (cell r (some ⟨i,a⟩)) := by
      unfold marginal
      rw [Finset.sum_eq_single (cell r (some ⟨i,a⟩))]
      · simp [cell]
      · intro x _ hx
        by_cases ha : x i = a.succ
        · rw [if_pos ha]
          apply outer
          rintro k rfl
          exact hx (congrArg (cell r) (locate k ha))
        · simp [ha]
      · simp
    rw [← he,hv]
  have rest (x : J r) (hx : x ≠ cell r none) : v x = 0 := by
    by_cases he : ∃ k, cell r k = x
    · obtain ⟨k,rfl⟩ := he
      rcases k with _ | ⟨i,a⟩
      · contradiction
      · exact single i a
    · exact outer x (by simpa using he)
  have hbase : mass v = v (cell r none) := by
    rw [total,Finset.sum_eq_single (cell r none)]
    · intro x _ hx; exact rest x hx
    · simp
  funext x
  by_cases hx : x = cell r none
  · subst x; exact hbase.symm.trans hm
  · exact rest x hx

private theorem sufficient : Sufficient (holes r) := by
  classical
  intro p _ hp hchecks
  let q := joint (marginal p)
  have hn (i : Fin n) : ∑ a, marginal p i a = 1 := (sumMarg p i).trans ((total p).trans hp)
  have he : p - q = 0 := pivots (by rw [map_sub, total p,hp,show mass q = 1 from jMass hn,sub_self])
    (fun i a => by rw [← component,map_sub,component,component, show marginal q i a.succ = _ from jMarg hn i a.succ,sub_self])
    (fun x hx => sub_eq_zero.mpr (hchecks x hx))
  exact congrFun (sub_eq_zero.mp he)

private noncomputable def observe (T : Finset (J r)) : (J r → ℝ) →ₗ[ℝ] ((P r ⊕ T) → ℝ) :=
  LinearMap.pi (fun z => match z with
    | .inl none => mass
    | .inl (some ⟨i,a⟩) => mlin i a.succ
    | .inr x => LinearMap.proj x.val)

private theorem minBound {T : Finset (J r)} (hT : Sufficient T) :
    (∏ i, (r i+1)) ≤ 1 + ∑ i, r i + T.card := by
  classical
  have inj : Function.Injective (observe T) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hz
    have hm : mass v = 0 := congrFun hz (.inl none)
    have ha (i : Fin n) (a : Fin (r i)) : marginal v i a.succ = 0 :=
      (component i a.succ v).symm.trans (congrFun hz (.inl (some ⟨i,a⟩)))
    have all (i : Fin n) (a : Fin (r i + 1)) : marginal v i a = 0 := by
      refine Fin.cases ?_ (ha i) a
      have h := sumMarg v i
      rw [Fin.sum_univ_succ,hm] at h
      simpa [ha] using h
    let w (i : Fin n) (_ : Fin (r i +1)) : ℝ := ((r i + 1 : ℕ) : ℝ)⁻¹
    have hw (i : Fin n) : ∑ a, w i a = 1 := by simp [w, show ((r i : ℝ) + 1) ≠ 0 by positivity]
    let u := joint w
    have hconst (x : J r) : u x = u (cell r none) := rfl
    have hu : 0 < u (cell r none) := by dsimp [u,joint,w]; positivity
    let M := ∑ j, |v j|
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
    let ε := u (cell r none) / (M+1)
    have hε : 0 < ε := div_pos hu (by linarith)
    let p := u + ε • v
    have hp (x : J r) : 0 ≤ p x := by
      have hle : |v x| ≤ M := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ x)
      have hprod : ε * (M+1) = u (cell r none) := div_mul_cancel₀ _ (by linarith)
      change 0 ≤ u x + ε * v x
      rw [hconst]
      nlinarith [mul_nonneg hε.le (show 0 ≤ M + v x by linarith [neg_abs_le (v x)])]
    have hm' : mass p = 1 := by
      change mass (u + ε • v) = _
      rw [map_add,map_smul,hm,smul_zero,add_zero]
      exact jMass hw
    have hmar (i : Fin n) (a : Fin (r i+1)) : marginal p i a = w i a := by
      rw [← component]
      change mlin i a (u + ε • v) = _
      rw [map_add,map_smul,component i a u,component i a v,all,smul_zero,add_zero]
      exact jMarg hw i a
    have hind := hT p hp ((total p).symm.trans hm') (by
      intro x hx
      have hv : v x = 0 := congrFun hz (.inr ⟨x,hx⟩)
      change u x + ε * v x = _
      simp [hv,hmar,u,joint])
    funext x
    have hh := hind x
    simp only [hmar] at hh
    change u x + ε * v x = u x at hh
    exact (mul_eq_zero.mp (by linarith : ε * v x = 0)).resolve_left hε.ne'
  have hdim := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_fintype_fun_eq_card,P,J,Joint,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hdim
end OMA.X_mo_188724
open OMA.X_mo_188724
theorem OMA.solution : type_of% @OMA.S_mo_188724.main := by
  classical
  intro n _ r
  have hc : (holes r).card = (∏ i, (r i+1)) - (1 + ∑ i, r i) := by
    simp [holes,Finset.card_compl,Finset.card_image_of_injective _ cellInj,P,J,Joint,Nat.add_comm]
  exact ⟨holes r,sufficient,hc,fun T hT => hc ▸ (Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm] using minBound hT))⟩
