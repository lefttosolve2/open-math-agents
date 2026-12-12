import OMAStatements.S_mo_499836
import Mathlib.Tactic
import Mathlib.Algebra.Order.Ring.Abs

open OMA.S_mo_499836

namespace OMA.P_mo_499836

def normZ (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

lemma normZ_nonneg (z : ℤ × ℤ) : 0 ≤ normZ z := by
  unfold normZ
  nlinarith [sq_nonneg (z.1 - z.2), sq_nonneg z.1, sq_nonneg z.2]

lemma normZ_mul (z w : ℤ × ℤ) :
    normZ (eisIntMul z w) = normZ z * normZ w := by
  simp only [normZ, eisIntMul]
  ring

lemma norm_unit (z : ℤ × ℤ) (h : isEisIntUnit z) :
    eisNorm (eisEmbed z) = 1 := by
  obtain ⟨w, hw⟩ := h
  have hp : normZ z * normZ w = 1 := by
    rw [← normZ_mul, hw]
    norm_num [normZ]
  have hwpos : 1 ≤ normZ w := by
    by_contra hn
    have hz : normZ w = 0 := by
      have := normZ_nonneg w
      omega
    simp [hz] at hp
  have hle : normZ z ≤ 1 := by
    calc
      normZ z = normZ z * 1 := by ring
      _ ≤ normZ z * normZ w :=
        mul_le_mul_of_nonneg_left hwpos (normZ_nonneg z)
      _ = 1 := hp
  have hn : normZ z = 1 := by
    have := normZ_nonneg z
    by_contra hne
    have hz : normZ z = 0 := by omega
    simp [hz] at hp
  simp only [eisNorm, eisEmbed, Prod.fst, Prod.snd]
  unfold normZ at hn
  exact_mod_cast hn

lemma cube_injective : Function.Injective (fun a : ℚ => a ^ 3) :=
  Odd.pow_injective (by decide : Odd (3 : ℕ))

lemma cube_roots (x : ℚ × ℚ) : eisPow x 3 = (1, 0) ↔
    x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, -1) := by
  obtain ⟨a, b⟩ := x
  constructor
  · intro h
    have ha : a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 1 := by
      have hh := congrArg Prod.fst h
      simp only [eisPow, eisMul] at hh
      linear_combination hh
    have hb : a * b * (a - b) = 0 := by
      have hh := congrArg Prod.snd h
      simp only [eisPow, eisMul] at hh
      linear_combination (1 / 3 : ℚ) * hh
    rcases mul_eq_zero.mp hb with hab | hab
    · rcases mul_eq_zero.mp hab with rfl | rfl
      · have he : b = 1 := cube_injective (by simpa using ha)
        simp [he]
      · have he : a = 1 := cube_injective (by simpa using ha)
        simp [he]
    · obtain rfl := sub_eq_zero.mp hab
      have he : a = -1 := cube_injective (by
        change a ^ 3 = (-1 : ℚ) ^ 3
        linear_combination -ha)
      simp [he]
  · rintro (h | h | h) <;> rw [h] <;> norm_num [eisPow, eisMul]

lemma embed_inj {w z : ℤ × ℤ} (h : eisEmbed w = eisEmbed z) : w = z := by
  apply Prod.ext
  · have hh : (w.1 : ℚ) = (z.1 : ℚ) := congrArg Prod.fst h
    exact_mod_cast hh
  · have hh : (w.2 : ℚ) = (z.2 : ℚ) := congrArg Prod.snd h
    exact_mod_cast hh

lemma cube_lift (x : ℚ × ℚ) (h : eisPow x 3 = (1, 0)) :
    ∃! z : ℤ × ℤ, isEisIntUnit z ∧ eisEmbed z = x := by
  have lift (z w : ℤ × ℤ) (hm : eisIntMul z w = (1, 0)) (he : eisEmbed z = x) :
      ∃! z : ℤ × ℤ, isEisIntUnit z ∧ eisEmbed z = x :=
    ⟨z, ⟨⟨w, hm⟩, he⟩, fun _ hz => embed_inj (hz.2.trans he.symm)⟩
  rcases (cube_roots x).mp h with rfl | rfl | rfl
  · exact lift (1, 0) (1, 0) (by decide) (by norm_num [eisEmbed])
  · exact lift (0, 1) (-1, -1) (by decide) (by norm_num [eisEmbed])
  · exact lift (-1, -1) (0, 1) (by decide) (by norm_num [eisEmbed])

end OMA.P_mo_499836

open OMA.P_mo_499836

theorem OMA.solution : type_of% @OMA.S_mo_499836.main := by
  refine ⟨?_, ⟨norm_unit, ?_, ?_, cube_roots, cube_lift⟩, ?_, ?_⟩
  · intro N n _ hn q hq
    have ha : |q| = 1 :=
      (abs_pow_eq_one q (n := n) (by omega)).mp (by simp [hq])
    have he : q = 1 ∨ q = -1 := by
      by_cases h : 0 ≤ q
      · exact Or.inl (by rwa [abs_of_nonneg h] at ha)
      · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)] at ha; linarith)
    refine ⟨he, ?_⟩
    rcases he with rfl | rfl <;>
      exact ⟨by norm_num, ⟨0, by simp [Rat.den_neg_eq_den, Rat.den_one]⟩,
        ⟨0, by simp [Rat.den_neg_eq_den, Rat.den_one]⟩⟩
  · norm_num [eisNorm, eisEmbed]
  · intro h
    have hn := norm_unit (3, 0) h
    norm_num [eisNorm, eisEmbed] at hn
  · intro G M A R invG actM actA actR zeroM addM oneA mulA oneR mulR
      i n hinv hinv' _ hmul hinj hact htors hsurj
    refine ⟨?_, ?_, ?_⟩
    · intro f g h
      exact funext fun x => hinj _ _ (h x)
    · intro f hf he
      constructor
      · intro x y
        dsimp only
        rw [hf x y, hmul]
      · intro g x
        dsimp only
        rw [← hact, ← he g, hinv]
    · intro ψ hψ hz hg
      have hp (x : M) (k : ℕ) :
          ψ (iterAdd zeroM addM k x) = iterMul oneA mulA k (ψ x) := by
        induction k with
        | zero => exact hz
        | succ k ih => rw [iterAdd, iterMul, hψ, ih]
      have hr (x : M) : ∃ r : R, i r = ψ x := by
        apply hsurj
        rw [← hp, htors, hz]
      choose f hf using hr
      refine ⟨f, ?_, ?_, hf⟩
      · intro x y
        apply hinj
        rw [hf, hmul, hf, hf, hψ]
      · intro g x
        apply hinj
        have hh := hg g (actM g x)
        rw [hinv'] at hh
        rw [hf, hact, hf, hh]
  · refine ⟨?_, by decide, by decide⟩
    intro p hp hd x hf hx
    have hk : ∀ k : ℕ, (p : ℤ) ∣ (x - 1) ^ k → (p : ℤ) ∣ x - 1 := by
      intro k h
      induction k with
      | zero =>
        rw [pow_zero] at h
        have he := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h
        omega
      | succ k ih =>
        rw [pow_succ] at h
        exact (hd _ _ h).elim ih id
    apply hk p
    simpa using dvd_sub hx hf
