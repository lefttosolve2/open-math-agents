import OMAStatements.S_mo_482141

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex
open OMA.S_mo_482141

private lemma jChange {x : ℂ} (hx : x ≠ 0) (h : x - 1 ≠ 0) :
    jValue (x / (x - 1)) = jValue x := by
  have he : (x / (x - 1)) ^ 2 - x / (x - 1) = x / (x - 1) ^ 2 := by
    field_simp
    ring
  unfold jValue
  rw [he, show x ^ 2 - x = x * (x - 1) by ring]
  field_simp
  ring

private lemma lambdaChange (a b d k : ℂ) (ha : a ≠ 0) (hd : d ≠ 0)
    (h₁ : a ^ 8 + d ^ 8 = 1) (h₂ : -(b ^ 8) + 1 / d ^ 8 = 1) (hk : k ^ 2 = a ^ 8) :
    -(b ^ 8) = k ^ 2 / (k ^ 2 - 1) ∧ jValue (-(b ^ 8)) = jValue (k ^ 2) := by
  have h : k ^ 2 - 1 = -(d ^ 8) := by linear_combination hk + h₁
  have he : -(b ^ 8) = k ^ 2 / (k ^ 2 - 1) := by
    rw [h, show k ^ 2 = 1 - d ^ 8 by linear_combination hk + h₁]
    rw [eq_sub_of_add_eq h₂]
    field_simp
    ring
  exact ⟨he, he.symm ▸ jChange (hk ▸ pow_ne_zero 8 ha) (h.symm ▸ neg_ne_zero.mpr (pow_ne_zero 8 hd))⟩

private lemma quarticEval (c r : ℂ) :
    (quartic c).eval r = 4 * (r ^ 2 + 1) ^ 2 + c ^ 2 * r * (r ^ 2 - 1) := by
  simp [quartic]
  ring

private lemma octicEval (c k : ℂ) :
    (octic c).eval k = 16 * (2 * k ^ 2 - 1) ^ 4 + c ^ 4 * k ^ 2 * (k ^ 2 - 1) := by
  simp [octic]
  ring

private lemma normIdentity {t : ℂ} (ht : t ^ 4 = -1) (c k r : ℂ) (h : Related k r) :
    (octic c).eval k = (k ^ 2 - 1) ^ 4 *
      (quartic (t * c)).eval r * (quartic (t * c)).eval (-r) := by
  unfold Related at h
  have hp : (k ^ 2 - 1) * (r ^ 2 + 1) = 2 * k ^ 2 - 1 := by linear_combination h
  have hm : (k ^ 2 - 1) * (r ^ 2 - 1) = 1 := by linear_combination h
  symm
  calc
    _ = 16 * ((k ^ 2 - 1) * (r ^ 2 + 1)) ^ 4 -
        t ^ 4 * c ^ 4 * ((k ^ 2 - 1) * r ^ 2) * (k ^ 2 - 1) *
        ((k ^ 2 - 1) * (r ^ 2 - 1)) ^ 2 := by
          rw [quarticEval, quarticEval]
          ring
    _ = _ := by rw [hp, hm, h, ht, octicEval]; ring

private lemma octicValid {c k : ℂ} (h : (octic c).eval k = 0) : k ^ 2 - 1 ≠ 0 := by
  intro he
  rw [octicEval, sub_eq_zero.mp he] at h
  norm_num at h

private lemma quarticValid {c r : ℂ} (h : (quartic c).eval r = 0) :
    r ≠ 0 ∧ r ^ 2 - 1 ≠ 0 := by
  rw [quarticEval] at h
  constructor
  · rintro rfl
    norm_num at h
  · intro he
    rw [sub_eq_zero.mp he] at h
    norm_num at h

private lemma roots {t : ℂ} (ht : t ^ 4 = -1) (c k : ℂ) :
    (octic c).eval k = 0 ↔ ∃ r : ℂ, Related k r ∧ (quartic (t * c)).eval r = 0 := by
  constructor
  · intro ho
    have hk := octicValid ho
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (k ^ 2 / (k ^ 2 - 1)) (by decide : 0 < 2)
    have h : Related k r := by
      unfold Related
      rw [hr, mul_div_cancel₀ _ hk]
    rw [normIdentity ht c k r h, mul_assoc] at ho
    rcases mul_eq_zero.mp ((mul_eq_zero.mp ho).resolve_left (pow_ne_zero 4 hk)) with hp | hm
    · exact ⟨r, h, hp⟩
    · exact ⟨-r, by simpa [Related] using h, hm⟩
  · rintro ⟨r, h, hr⟩
    rw [normIdentity ht c k r h, hr, mul_zero, zero_mul]

private lemma uniqueRoot {t c : ℂ} (ht : t ^ 4 = -1) (hc : c ≠ 0)
    (k : ℂ) (ho : (octic c).eval k = 0) :
    ∃! r : ℂ, Related k r ∧ (quartic (t * c)).eval r = 0 := by
  obtain ⟨r, hr, hq⟩ := (roots ht c k).mp ho
  refine ⟨r, ⟨hr, hq⟩, ?_⟩
  rintro z ⟨hz, hqz⟩
  have hsq : z ^ 2 = r ^ 2 := mul_left_cancel₀ (octicValid ho) (hz.trans hr.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · exact he
  obtain ⟨hr₀, hr₁⟩ := quarticValid hq
  have ht₀ : t ≠ 0 := by rintro rfl; norm_num at ht
  rw [he, quarticEval] at hqz
  rw [quarticEval] at hq
  have h : 2 * (t * c) ^ 2 * r * (r ^ 2 - 1) = 0 := by linear_combination hq - hqz
  exact False.elim ((mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (pow_ne_zero 2 (mul_ne_zero ht₀ hc))) hr₀) hr₁) h)

private lemma twoLifts {t : ℂ} (ht : t ^ 4 = -1) (c r : ℂ)
    (hq : (quartic (t * c)).eval r = 0) :
    ∃ k : ℂ, k ≠ -k ∧ (octic c).eval k = 0 ∧ (octic c).eval (-k) = 0 ∧
      ∀ z : ℂ, Related z r ↔ z = k ∨ z = -k := by
  obtain ⟨hr₀, hr₁⟩ := quarticValid hq
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (r ^ 2 / (r ^ 2 - 1)) (by decide : 0 < 2)
  have hk₀ : k ≠ 0 := fun e => div_ne_zero (pow_ne_zero 2 hr₀) hr₁ (by rw [← hk, e]; norm_num)
  have hiff (z : ℂ) : Related z r ↔ z = k ∨ z = -k := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, hk, eq_div_iff hr₁]
    unfold Related
    constructor <;> intro h <;> linear_combination h
  refine ⟨k, fun e => hk₀ (CharZero.eq_neg_self_iff.mp e), ?_, ?_, hiff⟩
  · exact (roots ht c k).mpr ⟨r, (hiff k).mpr (.inl rfl), hq⟩
  · exact (roots ht c (-k)).mpr ⟨r, (hiff (-k)).mpr (.inr rfl), hq⟩

theorem OMA.solution : type_of% @OMA.S_mo_482141.main := by
  refine ⟨IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by decide : 0 < 4), lambdaChange, ?_⟩
  intro t ht c
  refine ⟨?_, ?_, ?_, normIdentity ht c, roots ht c, fun hc => uniqueRoot ht hc, twoLifts ht c⟩
  · intro y
    rw [mul_pow, show t ^ 5 = -(t) by rw [pow_succ, ht]; ring]
    ring
  · unfold quartic
    compute_degree!
  · unfold octic
    compute_degree!
