import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2
import Mathlib

/-!
# Pre-verified proof of PR #40935 H1 (`Erdos396.erdos_396.R1.H2.R1.H2.R2.H1`)
Small-prime (`p ≤ 17`) central-binomial carry concentration via base-p digit second moment.
Credit: @DPS0340
-/

namespace Scratch40935H1

open Finset

private lemma two_mul_div_eq_carry (n m : ℕ) (hm : 0 < m) :
    (2 * n) / m = 2 * (n / m) + if m ≤ 2 * (n % m) then 1 else 0 := by
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hlt : n % m < m := Nat.mod_lt n hm
  set q := n / m
  set r := n % m
  split_ifs with h
  · have h2 : 2 * n = m * (2 * q + 1) + (2 * r - m) := by
      have : m * (2 * q + 1) = 2 * (m * q) + m := by ring
      omega
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : 2 * r - m < m), add_zero]
  · have h2 : 2 * n = m * (2 * q) + 2 * r := by
      have : m * (2 * q) = 2 * (m * q) := by ring
      omega
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : 2 * r < m), add_zero]

private lemma factorization_centralBinom_eq_carries {p n b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (2 * n) < b) :
    (Nat.centralBinom n).factorization p =
      ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hmul : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n n)
    simpa [two_mul, Nat.add_sub_cancel] using h
  have hval_mul :
      padicValNat p n.centralBinom + padicValNat p n.factorial + padicValNat p n.factorial =
        padicValNat p (2 * n).factorial := by
    rw [← padicValNat.mul hcb_pos.ne' hfac_pos.ne',
        ← padicValNat.mul (Nat.mul_pos hcb_pos hfac_pos).ne' hfac_pos.ne', hmul]
  have hlog_le : Nat.log p n < b := (Nat.log_mono_right (by omega : n ≤ 2 * n)).trans_lt hb
  rw [padicValNat_factorial hb, padicValNat_factorial hlog_le] at hval_mul
  have hsum_eq :
      ∑ j ∈ Ico 1 b, (2 * n) / p ^ j =
        2 * (∑ j ∈ Ico 1 b, n / p ^ j) +
          ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    have hpt : ∀ j ∈ Ico 1 b,
        (2 * n) / p ^ j = 2 * (n / p ^ j) + if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 :=
      fun j _ => two_mul_div_eq_carry n (p ^ j) (pow_pos hp.pos j)
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  rw [Nat.factorization_def _ hp]
  omega

private lemma carries_ge_max_digits {p x B : ℕ} (hp : p.Prime) :
    ((range B).filter (fun j => (x / p ^ j) % p = p - 1)).card ≤
      x.centralBinom.factorization p := by
  let S := (range B).filter (fun j => (x / p ^ j) % p = p - 1)
  let T := (Ico 1 (Nat.log p (2 * x) + 1)).filter (fun a => p ^ a ≤ 2 * (x % p ^ a))
  rw [factorization_centralBinom_eq_carries hp (Nat.lt_succ_self _)]
  have hmaps : ∀ j ∈ S, j + 1 ∈ T := by
    intro j hj
    have hdig : (x / p ^ j) % p = p - 1 := (Finset.mem_filter.mp hj).2
    have hp2 : 2 ≤ p := hp.two_le
    have hmod_ge : (p - 1) * p ^ j ≤ x % p ^ (j + 1) := by
      have hdiv := Nat.div_add_mod (x % (p ^ j * p)) (p ^ j)
      rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd x (dvd_mul_right (p ^ j) p)] at hdiv
      rw [pow_succ, ← hdiv, hdig, mul_comm]
      exact Nat.le_add_right _ _
    have h2mod : p ^ (j + 1) ≤ 2 * (x % p ^ (j + 1)) := by
      have h2p : p ≤ 2 * (p - 1) := by omega
      calc p ^ (j + 1) = p ^ j * p := pow_succ p j
        _ = p * p ^ j := mul_comm _ _
        _ ≤ 2 * (p - 1) * p ^ j := Nat.mul_le_mul_right _ h2p
        _ = 2 * ((p - 1) * p ^ j) := by ring
        _ ≤ 2 * (x % p ^ (j + 1)) := Nat.mul_le_mul_left 2 hmod_ge
    have h2x : p ^ (j + 1) ≤ 2 * x := by
      have hle : x % p ^ (j + 1) ≤ x := Nat.mod_le x _
      omega
    have hlog : j + 1 ≤ Nat.log p (2 * x) := Nat.le_log_of_pow_le hp.one_lt h2x
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h2mod⟩
  have hinj : Set.InjOn (fun j : ℕ => j + 1) (S : Set ℕ) := fun _ _ _ _ h => Nat.succ.inj h
  exact Finset.card_le_card_of_injOn (fun j => j + 1) hmaps hinj

private lemma digits_inj {p B : ℕ} (hp : 0 < p) {x y : ℕ}
    (hx : x < p ^ B) (hy : y < p ^ B)
    (hdig : ∀ j < B, (x / p ^ j) % p = (y / p ^ j) % p) : x = y := by
  induction B generalizing x y with
  | zero =>
    simp at hx hy
    omega
  | succ k ih =>
    have hx' : x / p < p ^ k := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [pow_succ] at hx; exact hx)
    have hy' : y / p < p ^ k := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [pow_succ] at hy; exact hy)
    have hdiv_eq : x / p = y / p := by
      apply ih hx' hy'
      intro j hj
      have h := hdig (j + 1) (Nat.succ_lt_succ hj)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      exact h
    have hmod_eq : x % p = y % p := by
      simpa using hdig 0 (Nat.succ_pos k)
    have hx_rec := Nat.div_add_mod x p
    have hy_rec := Nat.div_add_mod y p
    rw [← hx_rec, ← hy_rec, hdiv_eq, hmod_eq]

private lemma chebyshev_max_digits {p B K : ℕ} (hp : 2 ≤ p) (hB : 2 * p * K ≤ B) :
    ((range (p ^ B)).filter (fun x =>
      ((range B).filter (fun j => (x / p ^ j) % p = p - 1)).card < K)).card * B ≤
      4 * p * p ^ B := by
  have hp_pos : 0 < p := by omega
  let Ω := Fin B → Fin p
  let target : Fin p := ⟨p - 1, by omega⟩
  let toVec : ℕ → Ω := fun x j => ⟨(x / p ^ (j : ℕ)) % p, Nat.mod_lt _ hp_pos⟩
  have htoVec_inj : Set.InjOn toVec (range (p ^ B) : Set ℕ) := by
    intro x hx y hy heq
    apply digits_inj hp_pos (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
    intro j hj
    have := congrArg (fun f : Ω => (f ⟨j, hj⟩ : ℕ)) heq
    exact this
  let BadNat := (range (p ^ B)).filter (fun x =>
    ((range B).filter (fun j => (x / p ^ j) % p = p - 1)).card < K)
  let BadVec := Finset.univ.filter (fun f : Ω =>
    (Finset.univ.filter (fun j : Fin B => f j = target)).card < K)
  have hmaps : ∀ x ∈ BadNat, toVec x ∈ BadVec := by
    intro x hx
    have hlt : ((range B).filter (fun j => (x / p ^ j) % p = p - 1)).card < K :=
      (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcard_eq : (Finset.univ.filter (fun j : Fin B => toVec x j = target)).card =
        ((range B).filter (fun j => (x / p ^ j) % p = p - 1)).card := by
      refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
      · intro j hj
        have heq : toVec x j = target := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, congrArg Fin.val heq⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro j hj
        obtain ⟨hjB, hdig⟩ := Finset.mem_filter.mp hj
        refine ⟨⟨j, Finset.mem_range.mp hjB⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hdig⟩, rfl⟩
    omega
  have hBad_le : BadNat.card ≤ BadVec.card :=
    Finset.card_le_card_of_injOn toVec hmaps (htoVec_inj.mono (Finset.filter_subset _ _))
  -- Exact finite-sum second moment over Ω = Fin B → Fin p
  have hΩcard : Fintype.card Ω = p ^ B := by simp [Ω]
  have hcnt1 : ∀ j : Fin B,
      p * (Finset.univ.filter (fun f : Ω => f j = target)).card = Fintype.card Ω := by
    intro j
    let ι : (↥(Finset.univ.erase j) → Fin p) → Ω := fun g i =>
      if h : i = j then target else g ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := (Finset.mem_erase.mp y.2).1
      have hx := congr_fun h y.1
      simp only [ι, dif_neg hy] at hx
      exact hx
    have himg : Finset.univ.image ι = Finset.univ.filter (fun f : Ω => f j = target) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨g, rfl⟩; simp [ι]
      · intro hfj
        refine ⟨fun y => f y.1, ?_⟩
        funext i
        by_cases h : i = j
        · subst h; simp [ι, hfj]
        · simp [ι, h]
    have hc : (Finset.univ.filter (fun f : Ω => f j = target)).card = p ^ (B - 1) := by
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
      simp
    have hB1 : 1 ≤ B := by
      have : 0 < B := Fin.pos j
      omega
    rw [hc, hΩcard, show p * p ^ (B - 1) = p ^ (1 + (B - 1)) by rw [pow_add, pow_one],
      show 1 + (B - 1) = B by omega]
  have hcnt2 : ∀ j₁ j₂ : Fin B, j₁ ≠ j₂ →
      p ^ 2 * (Finset.univ.filter (fun f : Ω => f j₁ = target ∧ f j₂ = target)).card = Fintype.card Ω := by
    intro j₁ j₂ hne
    let R : Finset (Fin B) := {j₁, j₂}
    let ι : (↥(Finset.univ \ R) → Fin p) → Ω := fun g i =>
      if h : i ∈ R then target else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := (Finset.mem_sdiff.mp y.2).2
      have hx := congr_fun h y.1
      simp only [ι, dif_neg hy] at hx
      exact hx
    have himg : Finset.univ.image ι = Finset.univ.filter (fun f : Ω => f j₁ = target ∧ f j₂ = target) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨g, rfl⟩
        have h1 : j₁ ∈ R := Finset.mem_insert_self j₁ {j₂}
        have h2 : j₂ ∈ R := Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
        simp [ι, h1, h2]
      · rintro ⟨h1, h2⟩
        refine ⟨fun y => f y.1, ?_⟩
        funext i
        by_cases hi : i ∈ R
        · simp only [ι, dif_pos hi]
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact h1.symm
          · rw [Finset.mem_singleton.mp hi']; exact h2.symm
        · simp only [ι, dif_neg hi]
    have hRcard : R.card = 2 := Finset.card_pair hne
    have hadd : R.card + (Finset.univ \ R).card = B := by
      rw [add_comm]
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
    have hc : (Finset.univ.filter (fun f : Ω => f j₁ = target ∧ f j₂ = target)).card =
        p ^ (Finset.univ \ R).card := by
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
      simp [Fintype.card_fin]
      congr 1
      omega
    rw [hc, hΩcard, ← pow_add, ← hRcard, hadd]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  let ind (j : Fin B) (f : Ω) : ℝ := if f j = target then 1 else 0
  let X (f : Ω) : ℝ := ∑ j : Fin B, ind j f
  have hX_eq : ∀ f : Ω, X f = ((Finset.univ.filter (fun j : Fin B => f j = target)).card : ℝ) := by
    intro f; simp only [X, ind, Finset.sum_boole]
  have hsum1 : ∀ j : Fin B, ∑ f : Ω, ind j f = (Fintype.card Ω : ℝ) / (p : ℝ) := by
    intro j
    have hcR : (p : ℝ) * ((Finset.univ.filter (fun f : Ω => f j = target)).card : ℝ) =
        (Fintype.card Ω : ℝ) := by exact_mod_cast hcnt1 j
    simp only [ind, Finset.sum_boole]
    field_simp [hpR.ne']
    linarith
  have hsum2 : ∀ j₁ j₂ : Fin B, j₁ ≠ j₂ →
      ∑ f : Ω, ind j₁ f * ind j₂ f = (Fintype.card Ω : ℝ) / (p : ℝ) ^ 2 := by
    intro j₁ j₂ hne
    have hcR : (p : ℝ) ^ 2 * ((Finset.univ.filter (fun f : Ω => f j₁ = target ∧ f j₂ = target)).card : ℝ) =
        (Fintype.card Ω : ℝ) := by exact_mod_cast hcnt2 j₁ j₂ hne
    have hprod : ∀ f : Ω, ind j₁ f * ind j₂ f = if f j₁ = target ∧ f j₂ = target then (1 : ℝ) else 0 := by
      intro f; dsimp only [ind]; split_ifs <;> simp_all
    simp_rw [hprod]
    simp only [Finset.sum_boole]
    field_simp [hpR.ne']
    linarith
  have hEX : ∑ f : Ω, X f = (B : ℝ) * ((Fintype.card Ω : ℝ) / (p : ℝ)) := by
    dsimp only [X]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hsum1 j]
    simp
  have hEX2 : ∑ f : Ω, (X f) ^ 2 ≤
      (B : ℝ) * ((Fintype.card Ω : ℝ) / (p : ℝ)) +
      (B : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) / (p : ℝ) ^ 2) := by
    have hexp : ∑ f : Ω, (X f) ^ 2 = ∑ j₁ : Fin B, ∑ j₂ : Fin B, ∑ f : Ω, ind j₁ f * ind j₂ f := by
      calc ∑ f : Ω, (X f) ^ 2
          = ∑ f : Ω, ∑ j₁ : Fin B, ∑ j₂ : Fin B, ind j₁ f * ind j₂ f := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [sq, Finset.sum_mul_sum]
        _ = ∑ j₁ : Fin B, ∑ f : Ω, ∑ j₂ : Fin B, ind j₁ f * ind j₂ f := Finset.sum_comm
        _ = ∑ j₁ : Fin B, ∑ j₂ : Fin B, ∑ f : Ω, ind j₁ f * ind j₂ f :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexp]
    have hinner : ∀ j₁ : Fin B,
        ∑ j₂ : Fin B, ∑ f : Ω, ind j₁ f * ind j₂ f ≤
          (Fintype.card Ω : ℝ) / (p : ℝ) + (B : ℝ) * ((Fintype.card Ω : ℝ) / (p : ℝ) ^ 2) := by
      intro j₁
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      have hdiag : ∑ f : Ω, ind j₁ f * ind j₁ f = (Fintype.card Ω : ℝ) / (p : ℝ) := by
        have hsq : ∀ f : Ω, ind j₁ f * ind j₁ f = ind j₁ f := fun f => by
          dsimp only [ind]; split_ifs <;> ring
        simp_rw [hsq]; exact hsum1 j₁
      have hoff : ∑ j₂ ∈ Finset.univ.erase j₁, ∑ f : Ω, ind j₁ f * ind j₂ f =
          ((Finset.univ.erase j₁).card : ℝ) * ((Fintype.card Ω : ℝ) / (p : ℝ) ^ 2) := by
        rw [Finset.sum_congr rfl fun j₂ hj₂ => hsum2 j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm]
        simp
      rw [hdiag, hoff]
      have hle : ((Finset.univ.erase j₁).card : ℝ) ≤ (B : ℝ) := by
        have : (Finset.univ.erase j₁).card ≤ B := by
          simp
        exact_mod_cast this
      have hnn : 0 ≤ (Fintype.card Ω : ℝ) / (p : ℝ) ^ 2 := by positivity
      nlinarith
    calc ∑ j₁ : Fin B, ∑ j₂ : Fin B, ∑ f : Ω, ind j₁ f * ind j₂ f
        ≤ ∑ _j₁ : Fin B, ((Fintype.card Ω : ℝ) / (p : ℝ) +
            (B : ℝ) * ((Fintype.card Ω : ℝ) / (p : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun j₁ _ => hinner j₁
      _ = (B : ℝ) * ((Fintype.card Ω : ℝ) / (p : ℝ)) +
          (B : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) / (p : ℝ) ^ 2) := by simp; ring
  let μ : ℝ := (B : ℝ) / (p : ℝ)
  have hvar : ∑ f : Ω, (X f - μ) ^ 2 ≤ (Fintype.card Ω : ℝ) * μ := by
    have hexp : ∑ f : Ω, (X f - μ) ^ 2 =
        (∑ f : Ω, (X f) ^ 2) - 2 * μ * (∑ f : Ω, X f) + (Fintype.card Ω : ℝ) * μ ^ 2 := by
      have h1 : ∀ f : Ω, (X f - μ) ^ 2 = (X f) ^ 2 - 2 * μ * X f + μ ^ 2 := fun f => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [hexp, hEX]
    dsimp only [μ] at hEX2 ⊢
    have hcancel :
        (B : ℝ) * ((Fintype.card Ω : ℝ) / (p : ℝ)) +
          (B : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) / (p : ℝ) ^ 2) -
        2 * ((B : ℝ) / (p : ℝ)) * ((B : ℝ) * ((Fintype.card Ω : ℝ) / (p : ℝ))) +
        (Fintype.card Ω : ℝ) * ((B : ℝ) / (p : ℝ)) ^ 2 =
        (Fintype.card Ω : ℝ) * ((B : ℝ) / (p : ℝ)) := by
      field_simp [hpR.ne']
      ring
    linarith
  have hμ_ge : 2 * (K : ℝ) ≤ μ := by
    have hBR : 2 * (p : ℝ) * (K : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    dsimp only [μ]
    rw [le_div_iff₀ hpR]
    linarith
  have hbad_sum : (BadVec.card : ℝ) * (μ / 2) ^ 2 ≤ ∑ f : Ω, (X f - μ) ^ 2 := by
    calc (BadVec.card : ℝ) * (μ / 2) ^ 2
        = ∑ _f ∈ BadVec, (μ / 2) ^ 2 := by simp
      _ ≤ ∑ f ∈ BadVec, (X f - μ) ^ 2 := by
          apply Finset.sum_le_sum
          intro f hf
          have hlt : (Finset.univ.filter (fun j : Fin B => f j = target)).card < K :=
            (Finset.mem_filter.mp hf).2
          have hleK : X f ≤ (K : ℝ) := by
            rw [hX_eq f]
            exact_mod_cast Nat.le_of_lt hlt
          nlinarith
      _ ≤ ∑ f : Ω, (X f - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun f => sq_nonneg _
  have hboundR : (BadVec.card : ℝ) * (B : ℝ) ≤ 4 * (p : ℝ) * (p ^ B : ℝ) := by
    by_cases hB0 : B = 0
    · simp [hB0]
    · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB0
      have hμpos : 0 < μ := by dsimp only [μ]; positivity
      have h1 : (BadVec.card : ℝ) * (μ / 2) ^ 2 ≤ (Fintype.card Ω : ℝ) * μ := hbad_sum.trans hvar
      have h2 : (BadVec.card : ℝ) * μ ≤ 4 * (Fintype.card Ω : ℝ) := by nlinarith
      have hΩR : (Fintype.card Ω : ℝ) = (p ^ B : ℝ) := by exact_mod_cast hΩcard
      rw [hΩR] at h2
      dsimp only [μ] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 hpR.le
      have hcancel : (BadVec.card : ℝ) * ((B : ℝ) / (p : ℝ)) * (p : ℝ) = (BadVec.card : ℝ) * (B : ℝ) := by
        field_simp [hpR.ne']
      linarith
  have hbound_nat : BadVec.card * B ≤ 4 * p * p ^ B := by exact_mod_cast hboundR
  exact (Nat.mul_le_mul_right B hBad_le).trans hbound_nat

private lemma card_multiples_shift (N i q : ℕ) (hi : i ≤ 18) (_hq : 0 < q) :
    ((range N).filter (fun m => 9 ≤ m ∧ q ∣ m + 9 - i)).card ≤ (N + 9) / q + 1 := by
  have hmaps : ∀ m ∈ (range N).filter (fun m => 9 ≤ m ∧ q ∣ m + 9 - i),
      (m + 9 - i) / q ∈ range ((N + 9) / q + 1) := by
    intro m hm
    obtain ⟨hmN, _, _⟩ := Finset.mem_filter.mp hm
    have hm_lt : m < N := Finset.mem_range.mp hmN
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hinj : Set.InjOn (fun m : ℕ => (m + 9 - i) / q)
      (((range N).filter (fun m => 9 ≤ m ∧ q ∣ m + 9 - i)) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    obtain ⟨_, h9₁, hd₁⟩ := Finset.mem_filter.mp hm₁
    obtain ⟨_, h9₂, hd₂⟩ := Finset.mem_filter.mp hm₂
    have h1 : q * ((m₁ + 9 - i) / q) = m₁ + 9 - i := Nat.mul_div_cancel' hd₁
    have h2 : q * ((m₂ + 9 - i) / q) = m₂ + 9 - i := Nat.mul_div_cancel' hd₂
    have h3 : m₁ + 9 - i = m₂ + 9 - i := by rw [← h1, ← h2, heq]
    omega
  calc ((range N).filter (fun m => 9 ≤ m ∧ q ∣ m + 9 - i)).card
      ≤ (range ((N + 9) / q + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (N + 9) / q + 1 := Finset.card_range _

theorem h1 : by
    classical
    exact ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L,
      C * ((Finset.range N).filter (fun m => ∃ p : ℕ, p.Prime ∧ p ≤ 17 ∧
        (m + 9).centralBinom.factorization p <
          (m.descFactorial 9).factorization p +
          ((m + 9).descFactorial 9).factorization p)).card ≤ N := by
  classical
  intro C
  let C1 : ℕ := C + 1
  let R : ℕ := 3000 * C1
  let K : ℕ := 18 * R
  let Bmin : ℕ := max (34 * K) (200000 * C1)
  let L : ℕ := max (17 ^ Bmin) (10000000 * C1)
  refine ⟨L, ?_⟩
  intro N hNL
  have hN_large : 10000000 * C1 ≤ N := (le_max_right _ _).trans hNL
  have hN_pow : 17 ^ Bmin ≤ N := (le_max_left _ _).trans hNL
  let BadAll := (range N).filter (fun m => ∃ p : ℕ, p.Prime ∧ p ≤ 17 ∧
    (m + 9).centralBinom.factorization p <
      (m.descFactorial 9).factorization p + ((m + 9).descFactorial 9).factorization p)
  -- For each prime p ≤ 17, bound bad m ∈ [9, N)
  have hper_p : ∀ p ∈ (range 18).filter Nat.Prime,
      40 * C1 * ((range N).filter (fun m => 9 ≤ m ∧
        (m + 9).centralBinom.factorization p <
          (m.descFactorial 9).factorization p + ((m + 9).descFactorial 9).factorization p)).card ≤ N := by
    intro p hp_mem
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hp17 : p ≤ 17 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1)
    let S_p := (range N).filter (fun m => 9 ≤ m ∧
      (m + 9).centralBinom.factorization p <
        (m.descFactorial 9).factorization p + ((m + 9).descFactorial 9).factorization p)
    let S_div := (range 18).biUnion (fun i =>
      (range N).filter (fun m => 9 ≤ m ∧ p ^ R ∣ m + 9 - i))
    let S_car := (range N).filter (fun m => 9 ≤ m ∧ (m + 9).centralBinom.factorization p < K)
    have hsplit : S_p ⊆ S_div ∪ S_car := by
      intro m hm
      obtain ⟨hmN, hm9, hlt⟩ := Finset.mem_filter.mp hm
      by_cases hcar : (m + 9).centralBinom.factorization p < K
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmN, hm9, hcar⟩)
      · apply Finset.mem_union_left
        by_contra hnotDiv
        have hltR : ∀ i < 18, (m + 9 - i).factorization p < R := by
          intro i hi
          by_contra hge
          apply hnotDiv
          have hne : m + 9 - i ≠ 0 := by omega
          have hdvd : p ^ R ∣ m + 9 - i := (hp.pow_dvd_iff_le_factorization hne).mpr (by omega)
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
            Finset.mem_filter.mpr ⟨hmN, hm9, hdvd⟩⟩
        have hdesc1 : (m.descFactorial 9).factorization p ≤ 9 * R := by
          rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
          · simp only [Finsupp.finsetSum_apply]
            calc ∑ j ∈ range 9, (m - j).factorization p
                ≤ ∑ _j ∈ range 9, R := by
                  apply Finset.sum_le_sum
                  intro j hj
                  have hj9 : j < 9 := Finset.mem_range.mp hj
                  have heq : m - j = m + 9 - (j + 9) := by omega
                  rw [heq]
                  exact Nat.le_of_lt (hltR (j + 9) (by omega))
              _ = 9 * R := by simp
          · intro j hj; have := Finset.mem_range.mp hj; omega
        have hdesc2 : ((m + 9).descFactorial 9).factorization p ≤ 9 * R := by
          rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
          · simp only [Finsupp.finsetSum_apply]
            calc ∑ j ∈ range 9, (m + 9 - j).factorization p
                ≤ ∑ _j ∈ range 9, R := by
                  apply Finset.sum_le_sum
                  intro j hj
                  have hj9 : j < 9 := Finset.mem_range.mp hj
                  exact Nat.le_of_lt (hltR j (by omega))
              _ = 9 * R := by simp
          · intro j hj; have := Finset.mem_range.mp hj; omega
        omega
    -- Bound S_div
    have hSdiv_le : 80 * C1 * S_div.card ≤ N := by
      have hpR_ge : 3000 * C1 ≤ p ^ R := by
        calc 3000 * C1 = R := rfl
          _ ≤ 2 ^ R := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ p ^ R := Nat.pow_le_pow_left hp.two_le R
      have h1 : S_div.card ≤ 18 * ((N + 9) / p ^ R + 1) := by
        calc S_div.card
            ≤ ∑ i ∈ range 18, ((range N).filter (fun m => 9 ≤ m ∧ p ^ R ∣ m + 9 - i)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ range 18, ((N + 9) / p ^ R + 1) :=
              Finset.sum_le_sum fun i hi =>
                card_multiples_shift N i (p ^ R) (by have := Finset.mem_range.mp hi; omega) (pow_pos hp.pos R)
          _ = 18 * ((N + 9) / p ^ R + 1) := by simp
      have hdiv_le : (N + 9) / p ^ R ≤ (N + 9) / (3000 * C1) :=
        Nat.div_le_div_left hpR_ge (by dsimp [C1]; omega)
      have hmul_div : 3000 * C1 * ((N + 9) / (3000 * C1)) ≤ N + 9 :=
        Nat.mul_div_le (N + 9) (3000 * C1)
      have hSdiv_mul : 80 * C1 * S_div.card ≤ 80 * C1 * (18 * ((N + 9) / (3000 * C1) + 1)) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left 18 (Nat.add_le_add_right hdiv_le 1)))
      have hbound : 3000 * (80 * C1 * S_div.card) ≤ 3000 * N := by
        have hstep : 3000 * (80 * C1 * (18 * ((N + 9) / (3000 * C1) + 1))) =
            1440 * (3000 * C1 * ((N + 9) / (3000 * C1))) + 4320000 * C1 := by ring
        have hle1 : 3000 * (80 * C1 * S_div.card) ≤ 1440 * (N + 9) + 4320000 * C1 := by
          have := Nat.mul_le_mul_left 3000 hSdiv_mul
          nlinarith
        omega
      omega
    -- Bound S_car via chebyshev_max_digits
    let B : ℕ := Nat.log p (N + 9) + 1
    have hB_ge : Bmin ≤ B := by
      have hpBmin : p ^ Bmin ≤ N + 9 := by
        calc p ^ Bmin ≤ 17 ^ Bmin := Nat.pow_le_pow_left hp17 Bmin
          _ ≤ N := hN_pow
          _ ≤ N + 9 := Nat.le_add_right N 9
      have hlog : Bmin ≤ Nat.log p (N + 9) := Nat.le_log_of_pow_le hp.one_lt hpBmin
      dsimp [B]; omega
    have hB_K : 2 * p * K ≤ B := by
      have : 2 * p * K ≤ 34 * K := by nlinarith
      exact this.trans ((le_max_left _ _).trans hB_ge)
    have hB_big : 200000 * C1 ≤ B := (le_max_right _ _).trans hB_ge
    have hpB_gt : N + 9 < p ^ B := Nat.lt_pow_succ_log_self hp.one_lt (N + 9)
    have hpB_le : p ^ B ≤ 17 * (N + 9) := by
      have h1 : p ^ Nat.log p (N + 9) ≤ N + 9 := Nat.pow_log_le_self p (by omega)
      calc p ^ B = p ^ Nat.log p (N + 9) * p := by dsimp [B]; rw [pow_succ]
        _ ≤ (N + 9) * 17 := Nat.mul_le_mul h1 hp17
        _ = 17 * (N + 9) := mul_comm _ _
    have hScar_le_cheb : S_car.card ≤
        ((range (p ^ B)).filter (fun x =>
          ((range B).filter (fun j => (x / p ^ j) % p = p - 1)).card < K)).card := by
      refine Finset.card_le_card_of_injOn (fun m => m + 9) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
      intro m hm
      obtain ⟨hmN, _, hlt⟩ := Finset.mem_filter.mp hm
      have hm_lt : m < N := Finset.mem_range.mp hmN
      have hdig_lt := (carries_ge_max_digits (x := m + 9) (B := B) hp).trans_lt hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show m + 9 < p ^ B by omega), hdig_lt⟩
    have hcheb := chebyshev_max_digits hp.two_le hB_K
    have hScar_B : S_car.card * B ≤ 4 * 17 * (17 * (N + 9)) := by
      calc S_car.card * B
          ≤ ((range (p ^ B)).filter (fun x =>
              ((range B).filter (fun j => (x / p ^ j) % p = p - 1)).card < K)).card * B :=
            Nat.mul_le_mul_right B hScar_le_cheb
        _ ≤ 4 * p * p ^ B := hcheb
        _ ≤ 4 * 17 * (17 * (N + 9)) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hp17) hpB_le
    have hScar_le : 80 * C1 * S_car.card ≤ N := by
      have h1 : S_car.card * (200000 * C1) ≤ 4 * 17 * (17 * (N + 9)) :=
        (Nat.mul_le_mul_left S_car.card hB_big).trans hScar_B
      have h2 : 200000 * (80 * C1 * S_car.card) = 80 * (S_car.card * (200000 * C1)) := by ring
      have hN1 : 10000000 ≤ N := by dsimp only [C1] at hN_large; omega
      have h3 : 80 * (4 * 17 * (17 * (N + 9))) ≤ 200000 * N := by linarith
      have h4 : 200000 * (80 * C1 * S_car.card) ≤ 200000 * N := by
        rw [h2]; exact (Nat.mul_le_mul_left 80 h1).trans h3
      exact Nat.le_of_mul_le_mul_left h4 (by decide)
    have hSp_le : S_p.card ≤ S_div.card + S_car.card :=
      (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have h80 : 2 * (40 * C1 * S_p.card) ≤ 2 * N := by
      have : 80 * C1 * S_p.card ≤ 80 * C1 * S_div.card + 80 * C1 * S_car.card := by
        linarith [Nat.mul_le_mul_left (80 * C1) hSp_le]
      linarith
    exact Nat.le_of_mul_le_mul_left h80 (by decide)
  -- Combine over all primes p ≤ 17 plus m < 9
  have hBadAll_sub : BadAll ⊆ range 9 ∪
      ((range 18).filter Nat.Prime).biUnion (fun p =>
        (range N).filter (fun m => 9 ≤ m ∧
          (m + 9).centralBinom.factorization p <
            (m.descFactorial 9).factorization p + ((m + 9).descFactorial 9).factorization p)) := by
    intro m hm
    obtain ⟨hmN, p, hp, hp17, hlt⟩ := Finset.mem_filter.mp hm
    by_cases hm9 : m < 9
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hm9)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
        Finset.mem_filter.mpr ⟨hmN, by omega, hlt⟩⟩)
  have hprimes_card : ((range 18).filter Nat.Prime).card ≤ 18 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hsum_le : 40 * C1 * BadAll.card ≤ 40 * C1 * 9 + 18 * N := by
    have h1 : BadAll.card ≤ 9 + ∑ p ∈ (range 18).filter Nat.Prime,
        ((range N).filter (fun m => 9 ≤ m ∧
          (m + 9).centralBinom.factorization p <
            (m.descFactorial 9).factorization p + ((m + 9).descFactorial 9).factorization p)).card := by
      calc BadAll.card
          ≤ (range 9).card + (((range 18).filter Nat.Prime).biUnion _).card :=
            (Finset.card_le_card hBadAll_sub).trans (Finset.card_union_le _ _)
        _ ≤ 9 + ∑ p ∈ (range 18).filter Nat.Prime, _ := by
            rw [Finset.card_range]
            exact Nat.add_le_add_left Finset.card_biUnion_le 9
    have h2 : 40 * C1 * ∑ p ∈ (range 18).filter Nat.Prime,
        ((range N).filter (fun m => 9 ≤ m ∧
          (m + 9).centralBinom.factorization p <
            (m.descFactorial 9).factorization p + ((m + 9).descFactorial 9).factorization p)).card ≤
        18 * N := by
      rw [Finset.mul_sum]
      calc ∑ p ∈ (range 18).filter Nat.Prime, 40 * C1 * _
          ≤ ∑ _p ∈ (range 18).filter Nat.Prime, N := Finset.sum_le_sum hper_p
        _ = ((range 18).filter Nat.Prime).card * N := by simp
        _ ≤ 18 * N := Nat.mul_le_mul_right N hprimes_card
    linarith [Nat.mul_le_mul_left (40 * C1) h1]
  have h40 : 40 * (C * BadAll.card) ≤ 40 * N := by
    have hCle : C ≤ C1 := by dsimp [C1]; omega
    have h1 : 40 * C * BadAll.card ≤ 40 * C1 * BadAll.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hCle)
    linarith
  exact Nat.le_of_mul_le_mul_left h40 (by decide)

end Scratch40935H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.H1 := Scratch40935H1.h1
