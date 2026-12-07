import OMAStatements.S_oeis_a216359

open PowerSeries Finset OMA.S_oeis_a216359
namespace Bala

noncomputable def B (t k : ℤ) : ℚ :=
  if k < 0 then 0 else Ring.choose (t : ℚ) k.toNat

lemma natB (t : ℤ) (k : ℕ) : B t k = gchoose t k := by
  simp [B, gchoose, Ring.choose_eq_smul, ← Polynomial.eval₂_smulOneHom_eq_smeval,
    ← Polynomial.eval_map, div_eq_inv_mul]

lemma pascal (t k : ℤ) : B (t+1) k = B t k + B t (k-1) := by
  cases k with
  | negSucc n => simp [B]
  | ofNat n =>
    cases n with
    | zero => simp [B]
    | succ n => simpa [B, show ¬((n:ℤ)<0) by omega, show ¬((n:ℤ)+1<0) by omega, add_comm] using Ring.choose_succ_succ (t : ℚ) n

lemma lower (t k : ℤ) : (t : ℚ) * B (t-1) (k-1) = (k : ℚ) * B t k := by
  cases k with
  | negSucc n => simp [B]
  | ofNat n =>
    cases n with
    | zero => simp [B]
    | succ n =>
      simpa [B, show ¬((n:ℤ)<0) by omega, show ¬((n:ℤ)+1<0) by omega, nsmul_eq_mul, Ring.choose_one_right, mul_comm] using
        (Ring.choose_smul_choose (t : ℚ) (n := n+1) (k := 1) (by omega)).symm

-- Multiplying this kernel by t recovers the weighted product of binomials,
-- while the kernel itself can also be evaluated at t = 0.
noncomputable def K (t k l : ℤ) : ℚ :=
  B t k * B t l - 2 * B (t-1) (k-1) * B t l + B t k * B (t-1) (l-1)

lemma Kstep (t k l : ℤ) : K (t+1) k l = K t k l + K t (k-1) l +
    K t k (l-1) + K t (k-1) (l-1) := by
  have p (i : ℤ) := pascal (t-1) i
  simp only [sub_add_cancel] at p
  simp only [K, add_sub_cancel_right]
  conv_lhs => rw [p (k-1), p (l-1), pascal t k, pascal t l]
  ring

noncomputable def W (r k l : ℤ) := K (r+2*k-l) k l

lemma step (r k l : ℤ) : W (r+1) k l = W r k l +
    W (r+2) (k-1) l + W (r-1) k (l-1) + W (r+1) (k-1) (l-1) := by
  unfold W
  convert Kstep (r+2*k-l) k l using 1 <;> ring_nf

lemma neg (r k l : ℤ) (h : k < 0 ∨ l < 0) : W r k l = 0 := by
  rcases h with h | h
  · simp [W,K,B,h]; omega
  · simp [W,K,B,h]; omega

lemma scale (t k l : ℤ) : (t:ℚ) * K t k l = (t-2*k+l : ℤ) * (B t k * B t l : ℚ) := by
  unfold K
  push_cast
  linear_combination -2 * B t l * lower t k + B t k * lower t l

lemma zeroW (k l : ℕ) (h : 0<k+l) : W 0 k l = 0 := by
  simp only [W, zero_add]
  generalize ht : 2*(k:ℤ)-l = t
  have e := scale t k l
  rw [show t-2*(k:ℤ)+l=0 by omega] at e
  simp only [Int.cast_zero, zero_mul, mul_eq_zero, Int.cast_eq_zero] at e
  obtain rfl | e := e
  · have hk : 0 < k := by omega
    have hl : 0 < l := by omega
    simp [K,B,Ring.choose_zero_pos ℚ hk,Ring.choose_zero_pos ℚ hl]
  · exact e

-- Sum each diagonal. Shifting either coordinate multiplies its series by X.
noncomputable def series (f : ℤ → ℤ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ k ∈ range (n+1), f k ((n:ℤ)-k)

lemma shiftL (f : ℤ → ℤ → ℚ) (hf : ∀ l, f (-1) l = 0) :
    series (fun k l => f (k-1) l) = X*series f := by
  ext n
  cases n with
  | zero => simp [series,coeff_zero_eq_constantCoeff_apply,hf]
  | succ n => rw [coeff_succ_X_mul]; simp [series,sum_range_succ' _ (n+1),hf]

lemma shiftR (f : ℤ → ℤ → ℚ) (hf : ∀ k, f k (-1) = 0) :
    series (fun k l => f k (l-1)) = X*series f := by
  ext n
  cases n with
  | zero => simp [series,coeff_zero_eq_constantCoeff_apply,hf]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp [series,sum_range_succ _ (n+1),hf,show ∀ x : ℤ, (n:ℤ)+1-x-1=n-x by intro; omega]

noncomputable abbrev D (r : ℤ) := series (W r)

lemma Dstep (r : ℤ) :
    D (r+1) = D r + X*D (r+2) + X*D (r-1) + X*(X*D (r+1)) := by
  have hl (j : ℤ) := shiftL (W j) (fun l => neg j _ l (Or.inl (by decide)))
  have hr (j : ℤ) := shiftR (W j) (fun k => neg j k _ (Or.inr (by decide)))
  have hb := shiftL (fun k l => W (r+1) k (l-1)) (fun l => neg _ _ _ (Or.inl (by decide)))
  rw [← hr (r+1), ← hb, ← hl (r+2), ← hr (r-1)]
  ext n
  simp only [D,series,coeff_mk,map_add,← sum_add_distrib]
  exact sum_congr rfl fun k _ => step r _ _

lemma Dzero : D 0 = 1 := by
  ext n
  cases n with
  | zero => simp [D,series,W,K,B]
  | succ n =>
    simp only [coeff_one,if_neg (by omega : n+1≠0),D,series,coeff_mk]
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    rw [show ((n+1:ℕ):ℤ)-k = ((n+1-k:ℕ):ℤ) by omega]
    exact zeroW _ _ (by omega)

-- The diagonal series and the unit powers of A obey the same recurrence.
-- In each degree their difference is constant in r, and it vanishes at r = 0.
lemma powers (A : PowerSeries ℚ) (hc : constantCoeff A=1)
    (he : A^2=(1+X*A^2)*(A+X)) : D 1 = A := by
  let u := (isUnit_iff_constantCoeff.mpr (hc ▸ isUnit_one) : IsUnit A).unit
  let U (j : ℤ) : PowerSeries ℚ := ↑(u^j)
  have add (a b : ℤ) : U (a+b) = U a * U b := by simp [U,zpow_add]
  have one : U 1=A := by simp [U,u]
  have eq0 : U 2 = U 1+X*U 3+X*U 0+X*(X*U 2) := by
    norm_num [U,u]
    linear_combination he
  let E (r : ℤ) := D r - U r
  have ez : E 0=0 := by simp [E,Dzero,U]
  have es (r : ℤ) : E (r+1)=E r + X*(E (r+2)+E (r-1)+X*E (r+1)) := by
    have h := congrArg (fun x => x * U (r-1)) eq0
    simp only [add_mul,mul_assoc,←add] at h
    ring_nf at h
    dsimp only [E]
    linear_combination (norm := ring_nf) Dstep r - h
  have all (n : ℕ) : ∀ r, coeff n (E r)=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hs (r : ℤ) : coeff n (E (r+1)) = coeff n (E r) := by
        conv_lhs => rw [es r,map_add]
        cases n with
        | zero => simp
        | succ n =>
          rw [coeff_succ_X_mul,map_add,map_add,ih n (by omega),ih n (by omega)]
          cases n with
          | zero => simp
          | succ n => rw [coeff_succ_X_mul,ih n (by omega)]; simp
      intro r
      refine Int.inductionOn' (motive := fun r => coeff n (E r) = 0) r 0 ?_ ?_ ?_
      · rw [ez,map_zero]
      · exact fun i _ hi => (hs i).trans hi
      · intro i _ hi
        simpa using (hs (i-1)).symm.trans (by simpa using hi)
  have hE : E 1=0 := by ext n; simpa using all n 1
  exact (sub_eq_zero.mp hE).trans one

end Bala

open Bala in
theorem OMA.solution : type_of% @OMA.S_oeis_a216359.main := by
  intro A hA he n hn
  rw [←powers A hA he]
  simp only [D,series,coeff_mk,bala]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  let t : ℤ := -(n:ℤ)+3*k+1
  have h := scale t k (n-k : ℕ)
  rw [show t-2*(k:ℤ)+(n-k:ℕ)=1 by dsimp [t]; omega] at h
  change K _ _ _ = _ / (t:ℚ)
  rw [show 1+2*(k:ℤ)-((n:ℤ)-k)=t by dsimp [t]; ring,
      show (n:ℤ)-k=((n-k:ℕ):ℤ) by omega]
  apply (eq_div_iff (by exact_mod_cast (show t≠0 by dsimp [t]; omega))).2
  simpa only [Int.cast_one,one_mul,natB,mul_comm (K _ _ _) _] using h
