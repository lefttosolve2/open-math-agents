import OMAStatements.S_mo_398425
import Mathlib
-- Credit: @pankajarm

namespace OMA.X174w4C

open OMA.S_mo_398425

section
variable {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

def ipX (X : Finset α) (f g : α → K) : K := ∑ x ∈ X, f x * g x

lemma ip_lin_left (X : Finset α) (f g v : α → K) (c : K) :
    ipX X (fun x => f x + c * g x) v = ipX X f v + c * ipX X g v := by
  unfold ipX; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; ring

lemma ip_sub_left (X : Finset α) (f g v : α → K) (c : K) :
    ipX X (fun x => f x - c * g x) v = ipX X f v - c * ipX X g v := by
  unfold ipX; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _; ring

lemma ip_lin_right (X : Finset α) (h f g : α → K) (s c : K) :
    ipX X h (fun x => s * f x + c * g x) = s * ipX X h f + c * ipX X h g := by
  unfold ipX; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; ring

lemma self_pos (X : Finset α) (b : α → K) (x0 : α) (hx0 : x0 ∈ X) (hne : b x0 ≠ 0) :
    0 < ∑ x ∈ X, b x * b x :=
  Finset.sum_pos' (fun x _ => mul_self_nonneg _) ⟨x0, hx0, mul_self_pos.2 hne⟩

lemma self_zero (X : Finset α) (b : α → K) (h : ∑ x ∈ X, b x * b x ≤ 0) :
    ∀ x ∈ X, b x = 0 := by
  intro x hx
  by_contra hne
  have := self_pos X b x hx hne
  linarith

theorem farkas (X : Finset α) (J : Finset ι) : ∀ (a : ι → α → K) (b : α → K),
    (∃ c : ι → K, (∀ j ∈ J, 0 ≤ c j) ∧ ∀ x ∈ X, b x = ∑ j ∈ J, c j * a j x) ∨
    (∃ h : α → K, (∀ j ∈ J, 0 ≤ ipX X h (a j)) ∧ ipX X h b < 0) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro a b
    by_cases hb : ∀ x ∈ X, b x = 0
    · left; exact ⟨0, by simp, by simpa using hb⟩
    · right
      push Not at hb
      obtain ⟨x0, hx0, hne⟩ := hb
      refine ⟨fun x => -b x, by simp, ?_⟩
      have := self_pos X b x0 hx0 hne
      unfold ipX
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
  | insert k J hk ih =>
    intro a b
    rcases ih a b with ⟨c, hc0, hcb⟩ | ⟨h, hh, hb⟩
    · left
      refine ⟨Function.update c k 0, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hk)]; exact hc0 j hj
      · intro x hx
        rw [Finset.sum_insert hk, Function.update_self, zero_mul, zero_add, hcb x hx]
        apply Finset.sum_congr rfl; intro j hj
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hk)]
    · by_cases hak : 0 ≤ ipX X h (a k)
      · right
        refine ⟨h, ?_, hb⟩
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hak
        · exact hh j hj
      · push Not at hak
        set s := -ipX X h (a k) with hs
        have spos : 0 < s := by linarith
        have hk' : ipX X h (a k) = -s := by rw [hs]; ring
        rcases ih (fun j x => s * a j x + ipX X h (a j) * a k x)
            (fun x => s * b x + ipX X h b * a k x) with ⟨μ, hμ0, hμ⟩ | ⟨h', hh', hb'⟩
        · left
          refine ⟨Function.update μ k ((∑ j ∈ J, μ j * ipX X h (a j) - ipX X h b) / s), ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.1 hj with rfl | hj
            · rw [Function.update_self]
              apply div_nonneg _ spos.le
              have := Finset.sum_nonneg (fun j hj => mul_nonneg (hμ0 j hj) (hh j hj))
              linarith
            · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hk)]; exact hμ0 j hj
          · intro x hx
            rw [Finset.sum_insert hk, Function.update_self]
            have e : ∑ j ∈ J, Function.update μ k
                ((∑ j ∈ J, μ j * ipX X h (a j) - ipX X h b) / s) j * a j x =
                ∑ j ∈ J, μ j * a j x := by
              apply Finset.sum_congr rfl; intro j hj
              rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hk)]
            rw [e]
            have hx' := hμ x hx
            simp only [mul_add, Finset.sum_add_distrib] at hx'
            have e1 : ∑ j ∈ J, μ j * (s * a j x) = s * ∑ j ∈ J, μ j * a j x := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            have e2 : ∑ j ∈ J, μ j * (ipX X h (a j) * a k x) =
                (∑ j ∈ J, μ j * ipX X h (a j)) * a k x := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
            rw [e1, e2] at hx'
            field_simp
            linear_combination hx'
        · right
          refine ⟨fun x => h' x + (ipX X h' (a k) / s) * h x, ?_, ?_⟩
          · intro j hj
            rw [ip_lin_left]
            rcases Finset.mem_insert.1 hj with rfl | hj
            · rw [hk']; field_simp; ring_nf; exact le_refl _
            · have := hh' j hj
              rw [ip_lin_right] at this
              have e : ipX X h' (a j) + ipX X h' (a k) / s * ipX X h (a j) =
                  (s * ipX X h' (a j) + ipX X h (a j) * ipX X h' (a k)) / s := by
                field_simp
              rw [e]; exact div_nonneg this spos.le
          · rw [ip_lin_left]
            rw [ip_lin_right] at hb'
            have e : ipX X h' b + ipX X h' (a k) / s * ipX X h b =
                (s * ipX X h' b + ipX X h b * ipX X h' (a k)) / s := by
              field_simp
            rw [e]; exact div_neg_of_neg_of_pos hb' spos


lemma flen_le (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K)
    {γ : ι} (hγ : γ ∈ Γ) : familyLen X Γ hΓ w ρ ≤ curveLen X (w γ) ρ :=
  Finset.inf'_le _ hγ

lemma le_flen (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K)
    (m : K) (h : ∀ γ ∈ Γ, m ≤ curveLen X (w γ) ρ) : m ≤ familyLen X Γ hΓ w ρ :=
  Finset.le_inf' _ _ h

lemma flen_nonneg (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (hw : ∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x) (σ : α → K) (hσ : ∀ x ∈ X, 0 ≤ σ x) :
    0 ≤ familyLen X Γ hΓ w σ :=
  le_flen X Γ hΓ w σ 0 (fun γ hγ => Finset.sum_nonneg (fun x hx => mul_nonneg (hσ x hx) (hw γ hγ x hx)))

lemma energy_nonneg (X : Finset α) (σ : α → K) : 0 ≤ energy X σ :=
  Finset.sum_nonneg (fun x _ => mul_self_nonneg _)

lemma cs (X : Finset α) (σ ρ : α → K) : (ipX X σ ρ) ^ 2 ≤ energy X σ * energy X ρ := by
  have := Finset.sum_mul_sq_le_sq_mul_sq X σ ρ
  simpa [ipX, energy, sq] using this

lemma energy_sub (X : Finset α) (f g : α → K) (k : K) :
    energy X (fun x => f x - k * g x) = energy X f - 2 * k * ipX X f g + k ^ 2 * energy X g := by
  unfold energy ipX
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; ring

lemma energy_add (X : Finset α) (f g : α → K) (k : K) :
    energy X (fun x => f x + k * g x) = energy X f + 2 * k * ipX X g f + k ^ 2 * energy X g := by
  unfold energy ipX
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; ring

lemma dual_ineq (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (ρ σ : α → K) (hL : 0 < familyLen X Γ hΓ w ρ) (hD : SatisfiesBeurlingDual X Γ hΓ w ρ) :
    familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ * energy X ρ ≤ ipX X σ ρ := by
  set k := familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ with hk
  have h := hD (fun x => σ x - k * ρ x) (by
    intro γ hγ hγ0
    show 0 ≤ ipX X (fun x => σ x - k * ρ x) (w γ)
    rw [ip_sub_left]
    show 0 ≤ curveLen X (w γ) σ - k * curveLen X (w γ) ρ
    rw [hγ0, hk, div_mul_cancel₀ _ hL.ne']
    exact sub_nonneg.2 (flen_le X Γ hΓ w σ hγ))
  have h2 : ipX X (fun x => σ x - k * ρ x) ρ = ipX X σ ρ - k * energy X ρ := ip_sub_left X σ ρ ρ k
  change 0 ≤ ipX X (fun x => σ x - k * ρ x) ρ at h
  linarith

lemma dual_to_ext (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (hw : ∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x) (ρ : α → K) (hρ : ∀ x ∈ X, 0 ≤ ρ x)
    (hA : 0 < energy X ρ) (hL : 0 < familyLen X Γ hΓ w ρ)
    (hD : SatisfiesBeurlingDual X Γ hΓ w ρ) : IsExtremal X Γ hΓ w ρ := by
  refine ⟨hρ, hA, fun σ hσ hEσ => ?_⟩
  set L := familyLen X Γ hΓ w ρ
  set Lσ := familyLen X Γ hΓ w σ
  set A := energy X ρ
  set Eσ := energy X σ
  set p := ipX X σ ρ
  have h1 := dual_ineq X Γ hΓ w ρ σ hL hD
  have hLσ : 0 ≤ Lσ := flen_nonneg X Γ hΓ w hw σ hσ
  have h2 : Lσ * A ≤ L * p := by
    have : Lσ / L * A * L = Lσ * A := by field_simp
    nlinarith
  have h3 : (Lσ * A) ^ 2 ≤ (L * p) ^ 2 := pow_le_pow_left₀ (mul_nonneg hLσ hA.le) h2 2
  have h4 : p ^ 2 ≤ Eσ * A := cs X σ ρ
  have h5 : Lσ ^ 2 * A ≤ L ^ 2 * Eσ := by
    have : (Lσ ^ 2 * A) * A ≤ (L ^ 2 * Eσ) * A := by nlinarith
    exact le_of_mul_le_mul_right this hA
  rw [div_le_div_iff₀ hEσ hA]
  linarith

lemma exists_small (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ t : K, 0 < t ∧ ∀ i ∈ s, t ≤ f i := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨1, one_pos, by simp [hs]⟩
  · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image s f hs
    exact ⟨f i0, hf i0 hi0, hmin⟩

lemma ext_to_dual (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (hw : ∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x) (ρ : α → K)
    (hL : 0 < familyLen X Γ hΓ w ρ)
    (hE : IsExtremal X Γ hΓ w ρ) : SatisfiesBeurlingDual X Γ hΓ w ρ := by
  classical
  obtain ⟨hρ, hA, hmax⟩ := hE
  intro h hh
  by_contra hneg
  push Not at hneg
  set L := familyLen X Γ hΓ w ρ with hLdef
  set p := ∑ x ∈ X, h x * ρ x with hp
  set Ah := energy X h
  have hAh := energy_nonneg X h
  let f : ι → K := fun γ => if curveLen X (w γ) ρ = L then 1
    else (curveLen X (w γ) ρ - L) / (|curveLen X (w γ) h| + 1)
  have hf : ∀ γ ∈ Γ, 0 < f γ := by
    intro γ hγ
    simp only [f]
    split_ifs with hc
    · exact one_pos
    · apply div_pos _ (by positivity)
      have := flen_le X Γ hΓ w ρ hγ
      exact sub_pos.2 (lt_of_le_of_ne this (Ne.symm hc))
  obtain ⟨t1, ht1, ht1f⟩ := exists_small Γ f hf
  set t := min t1 (-p / (Ah + 1)) with htdef
  have htpos : 0 < t := lt_min ht1 (div_pos (by linarith) (by linarith))
  have ht2 : t * (Ah + 1) ≤ -p := by
    have : t ≤ -p / (Ah + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at this
  let σ : α → K := fun x => |ρ x + t * h x|
  have hσ : ∀ x ∈ X, 0 ≤ σ x := fun x _ => abs_nonneg _
  have hlen : ∀ γ ∈ Γ, L ≤ curveLen X (w γ) σ := by
    intro γ hγ
    have e1 : curveLen X (w γ) ρ + t * curveLen X (w γ) h ≤ curveLen X (w γ) σ := by
      have : ipX X (fun x => ρ x + t * h x) (w γ) ≤ ipX X σ (w γ) := by
        apply Finset.sum_le_sum; intro x hx
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (hw γ hγ x hx)
      rw [ip_lin_left] at this
      exact this
    by_cases hc : curveLen X (w γ) ρ = L
    · have := hh γ hγ hc
      have : 0 ≤ t * curveLen X (w γ) h := mul_nonneg htpos.le this
      linarith
    · have hft := ht1f γ hγ
      simp only [f, if_neg hc] at hft
      have htt : t ≤ (curveLen X (w γ) ρ - L) / (|curveLen X (w γ) h| + 1) :=
        le_trans (min_le_left _ _) hft
      rw [le_div_iff₀ (by positivity)] at htt
      have : -(t * |curveLen X (w γ) h|) ≤ t * curveLen X (w γ) h := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) htpos.le
      have : t * |curveLen X (w γ) h| ≤ t * (|curveLen X (w γ) h| + 1) := by nlinarith
      linarith
  have hLσ : L ≤ familyLen X Γ hΓ w σ := le_flen X Γ hΓ w σ L hlen
  have hEσ : energy X σ = energy X ρ + 2 * t * p + t ^ 2 * Ah := by
    have : energy X σ = energy X (fun x => ρ x + t * h x) := by
      unfold energy; apply Finset.sum_congr rfl; intro x _; exact abs_mul_abs_self _
    rw [this, energy_add]; rfl
  have hEσpos : 0 < energy X σ := by
    rcases lt_or_eq_of_le (energy_nonneg X σ) with hpos | hzero
    · exact hpos
    · exfalso
      have hz := self_zero X σ (le_of_eq hzero.symm)
      obtain ⟨γ0, hγ0⟩ := hΓ
      have h0 : curveLen X (w γ0) σ = 0 := by
        apply Finset.sum_eq_zero; intro x hx; rw [hz x hx, zero_mul]
      have := hlen γ0 hγ0
      linarith
  have hm := hmax σ hσ hEσpos
  have hlt : energy X σ < energy X ρ := by
    rw [hEσ]
    have : t * Ah ≤ -p - t := by nlinarith
    nlinarith
  have hsq : L ^ 2 ≤ familyLen X Γ hΓ w σ ^ 2 := pow_le_pow_left₀ hL.le hLσ 2
  rw [div_le_div_iff₀ hEσpos hA] at hm
  have : L ^ 2 * energy X ρ ≤ L ^ 2 * energy X σ := by nlinarith
  have := le_of_mul_le_mul_left this (by positivity)
  linarith


lemma hull_to_dual (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (ρ : α → K) (hH : InMinimalConicHull X Γ hΓ w ρ) : SatisfiesBeurlingDual X Γ hΓ w ρ := by
  obtain ⟨c, hc0, hcz, hρ⟩ := hH
  intro h hh
  have e : ∑ x ∈ X, h x * ρ x = ∑ γ ∈ Γ, c γ * curveLen X (w γ) h := by
    calc ∑ x ∈ X, h x * ρ x = ∑ x ∈ X, ∑ γ ∈ Γ, c γ * (h x * w γ x) := by
          apply Finset.sum_congr rfl; intro x hx; rw [hρ x hx, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro γ _; ring
      _ = ∑ γ ∈ Γ, ∑ x ∈ X, c γ * (h x * w γ x) := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro γ _; unfold curveLen; rw [Finset.mul_sum]
  rw [e]
  apply Finset.sum_nonneg; intro γ hγ
  by_cases hc : curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ
  · exact mul_nonneg (hc0 γ hγ) (hh γ hγ hc)
  · rw [hcz γ hγ hc, zero_mul]

lemma dual_to_hull (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (ρ : α → K) (hD : SatisfiesBeurlingDual X Γ hΓ w ρ) : InMinimalConicHull X Γ hΓ w ρ := by
  classical
  set L := familyLen X Γ hΓ w ρ
  rcases farkas X (Γ.filter (fun γ => curveLen X (w γ) ρ = L)) w ρ with
    ⟨c, hc0, hc⟩ | ⟨h, hh, hb⟩
  · refine ⟨fun γ => if curveLen X (w γ) ρ = L then c γ else 0, ?_, ?_, ?_⟩
    · intro γ hγ
      simp only
      split_ifs with h1
      · exact hc0 γ (Finset.mem_filter.2 ⟨hγ, h1⟩)
      · exact le_refl _
    · intro γ _ hne
      exact if_neg hne
    · intro x hx
      rw [hc x hx, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro γ _
      rw [ite_mul, zero_mul]
  · exfalso
    have := hD h (fun γ hγ hγ0 => hh γ (Finset.mem_filter.2 ⟨hγ, hγ0⟩))
    exact absurd this (not_le.2 hb)

lemma decomp (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (ρ : α → K) (hL : 0 < familyLen X Γ hΓ w ρ) (hH : InMinimalConicHull X Γ hΓ w ρ) :
    ∃ c : ι → K,
      (∀ γ ∈ Γ, 0 ≤ c γ) ∧
      (∀ γ ∈ Γ, curveLen X (w γ) ρ ≠ familyLen X Γ hΓ w ρ → c γ = 0) ∧
      (∀ x ∈ X, ρ x * ρ x = ∑ γ ∈ Γ, c γ * (ρ x * w γ x)) ∧
      (∑ γ ∈ Γ, c γ) = energy X ρ / familyLen X Γ hΓ w ρ ∧
      (energy X ρ = familyLen X Γ hΓ w ρ → (∑ γ ∈ Γ, c γ) = 1) := by
  obtain ⟨c, hc0, hcz, hρ⟩ := hH
  have hsum : (∑ γ ∈ Γ, c γ) = energy X ρ / familyLen X Γ hΓ w ρ := by
    rw [eq_div_iff hL.ne']
    have e : energy X ρ = ∑ γ ∈ Γ, c γ * curveLen X (w γ) ρ := by
      calc energy X ρ = ∑ x ∈ X, ∑ γ ∈ Γ, c γ * (ρ x * w γ x) := by
            unfold energy
            apply Finset.sum_congr rfl; intro x hx
            rw [show ρ x * ρ x = ρ x * ∑ γ ∈ Γ, c γ * w γ x by rw [← hρ x hx], Finset.mul_sum]
            apply Finset.sum_congr rfl; intro γ _; ring
        _ = ∑ γ ∈ Γ, ∑ x ∈ X, c γ * (ρ x * w γ x) := Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro γ _; unfold curveLen; rw [Finset.mul_sum]
    rw [e, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro γ hγ
    by_cases hc : curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ
    · rw [hc]
    · rw [hcz γ hγ hc, zero_mul, zero_mul]
  refine ⟨c, hc0, hcz, ?_, hsum, ?_⟩
  · intro x hx
    have : ∑ γ ∈ Γ, c γ * (ρ x * w γ x) = ρ x * ∑ γ ∈ Γ, c γ * w γ x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _; ring
    rw [this, ← hρ x hx]
  · intro he
    rw [hsum, he, div_self hL.ne']

lemma uniq (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K)
    (hw : ∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x) (ρ σ : α → K)
    (hρ : IsExtremal X Γ hΓ w ρ) (hσ : IsExtremal X Γ hΓ w σ)
    (hLρ : 0 < familyLen X Γ hΓ w ρ) (hLσ : 0 < familyLen X Γ hΓ w σ) :
    ∀ x ∈ X, σ x = (familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) * ρ x := by
  have hD := ext_to_dual X Γ hΓ w hw ρ hLρ hρ
  have h1 := dual_ineq X Γ hΓ w ρ σ hLρ hD
  obtain ⟨hρ0, hAρ, hmρ⟩ := hρ
  obtain ⟨hσ0, hAσ, hmσ⟩ := hσ
  have m1 := hmρ σ hσ0 hAσ
  have m2 := hmσ ρ hρ0 hAρ
  set Lρ := familyLen X Γ hΓ w ρ
  set Lσ := familyLen X Γ hΓ w σ
  set k := Lσ / Lρ with hk
  have hkpos : 0 < k := div_pos hLσ hLρ
  have heq : energy X σ = k ^ 2 * energy X ρ := by
    rw [div_le_div_iff₀ hAσ hAρ] at m1
    rw [div_le_div_iff₀ hAρ hAσ] at m2
    have : Lσ ^ 2 * energy X ρ = Lρ ^ 2 * energy X σ := le_antisymm m1 (by linarith)
    rw [hk, div_pow]
    field_simp
    linarith
  have hE := energy_sub X σ ρ k
  have hle : energy X (fun x => σ x - k * ρ x) ≤ 0 := by
    rw [hE]
    have : k * (k * energy X ρ) ≤ k * ipX X σ ρ := mul_le_mul_of_nonneg_left h1 hkpos.le
    nlinarith
  have hz := self_zero X (fun x => σ x - k * ρ x) hle
  intro x hx
  have := hz x hx
  linarith

theorem solveAll :
    ∀ {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
      (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K),
      (∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x) →
      (∀ ρ : α → K, (∀ x ∈ X, 0 ≤ ρ x) → 0 < energy X ρ → 0 < familyLen X Γ hΓ w ρ →
        (IsExtremal X Γ hΓ w ρ ↔ SatisfiesBeurlingDual X Γ hΓ w ρ) ∧
        (SatisfiesBeurlingDual X Γ hΓ w ρ ↔ InMinimalConicHull X Γ hΓ w ρ) ∧
        (InMinimalConicHull X Γ hΓ w ρ →
          ∃ c : ι → K,
            (∀ γ ∈ Γ, 0 ≤ c γ) ∧
            (∀ γ ∈ Γ, curveLen X (w γ) ρ ≠ familyLen X Γ hΓ w ρ → c γ = 0) ∧
            (∀ x ∈ X, ρ x * ρ x = ∑ γ ∈ Γ, c γ * (ρ x * w γ x)) ∧
            (∑ γ ∈ Γ, c γ) = energy X ρ / familyLen X Γ hΓ w ρ ∧
            (energy X ρ = familyLen X Γ hΓ w ρ → (∑ γ ∈ Γ, c γ) = 1))) ∧
      (∀ ρ σ : α → K,
        IsExtremal X Γ hΓ w ρ → IsExtremal X Γ hΓ w σ →
        0 < familyLen X Γ hΓ w ρ → 0 < familyLen X Γ hΓ w σ →
        ∀ x ∈ X, σ x = (familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) * ρ x) := by
  intro α ι K _ _ _ X Γ hΓ w hw
  refine ⟨fun ρ hρ hA hL => ⟨⟨ext_to_dual X Γ hΓ w hw ρ hL, dual_to_ext X Γ hΓ w hw ρ hρ hA hL⟩,
    ⟨dual_to_hull X Γ hΓ w ρ, hull_to_dual X Γ hΓ w ρ⟩, decomp X Γ hΓ w ρ hL⟩,
    fun ρ σ hρ hσ hLρ hLσ => uniq X Γ hΓ w hw ρ σ hρ hσ hLρ hLσ⟩

end
end OMA.X174w4C

theorem OMA.solution : type_of% @OMA.S_mo_398425.main := @OMA.X174w4C.solveAll
