import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R2 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
# Upper pair-window calibration and factorization into independent nine-offset blocks

For each offset `i : Fin 18`, the two assigned medium primes `p = f (i, 0)` and `q = f (i, 1)`
lie in `(2 * t^2, t^3]` with distinct residues `2 * i + 1` and `2 * i + 2` modulo `37`. Thus `p`
and `q` are distinct primes with `p * q ≤ t^6`, so the number of multiples of `p * q` in a shifted
dyadic interval of length `t^6` is at most `t^6 / (p * q) + 1 ≤ 2 * t^6 / (p * q)`. Multiplying
across all eighteen offsets bounds `localMass t` above by `2^18 * (t^6)^18` times the full
36-slot reciprocal prime sum.

Splitting `Fin 18 × Fin 2` into its lower nine offsets (`i < 9`, residues `1..18` mod `37`) and
upper nine offsets (`i ≥ 9`, residues `19..36` mod `37`) factors both the 36-slot reciprocal sum
and `halvesMass t` cleanly as products over two independent `Fin 9 × Fin 2` prime families,
canceling `(t^6)^16` and reducing the 18-offset estimate to the two separate 9-offset block bounds.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R2

open Finset

/-- Average simultaneous divisibility count across the lower nine offsets `m - 8, …, m`
for pairs of medium primes in residue classes `1, …, 18` modulo `37`. -/
def H1 : Prop :=
  ∃ C T : ℕ, ∀ t ≥ T,
    let P (k : Fin 9 × Fin 2) := (Finset.Ioc (2*t^2) (t^3)).filter
      (fun p => p.Prime ∧ p % 37 = 2*k.1.val + k.2.val + 1)
    let S (g : Fin 9 × Fin 2 → ℕ) := (Finset.Ico (t^6) (2*t^6)).filter
      (fun m => ∀ k : Fin 9 × Fin 2, g k ∣ m - 8 + k.1.val)
    (t : ℚ)^6 * (∑ g ∈ Fintype.«piFinset» P, ∏ k, (g k : ℚ)⁻¹) ≤
      (C : ℚ) * ((∑ g ∈ Fintype.«piFinset» P, (S g).card : ℕ) : ℚ)

/-- Average simultaneous divisibility count across the upper nine offsets `m + 1, …, m + 9`
for pairs of medium primes in residue classes `19, …, 36` modulo `37`. -/
def H2 : Prop :=
  ∃ C T : ℕ, ∀ t ≥ T,
    let P (k : Fin 9 × Fin 2) := (Finset.Ioc (2*t^2) (t^3)).filter
      (fun p => p.Prime ∧ p % 37 = 2*k.1.val + k.2.val + 19)
    let S (g : Fin 9 × Fin 2 → ℕ) := (Finset.Ico (t^6) (2*t^6)).filter
      (fun m => ∀ k : Fin 9 × Fin 2, g k ∣ m + 1 + k.1.val)
    (t : ℚ)^6 * (∑ g ∈ Fintype.«piFinset» P, ∏ k, (g k : ℚ)⁻¹) ≤
      (C : ℚ) * ((∑ g ∈ Fintype.«piFinset» P, (S g).card : ℕ) : ℚ)

section

private theorem count_pair_upper {X p q : ℕ} (hX : 8 ≤ X) (pp : p.Prime) (pq : q.Prime)
    (hne : p ≠ q) (i : ℕ) :
    ((Ico X (2 * X)).filter (fun m => p ∣ m - 8 + i ∧ q ∣ m - 8 + i)).card ≤
      X / (p * q) + 1 := by
  let M := p * q
  have hM : 0 < M := Nat.mul_pos pp.pos pq.pos
  have hcop : Nat.Coprime p q := (Nat.coprime_primes pp pq).mpr hne
  let S := (Ico X (2 * X)).filter (fun m => p ∣ m - 8 + i ∧ q ∣ m - 8 + i)
  change S.card ≤ X / M + 1
  by_cases hs : S.Nonempty
  · let m₀ := S.min' hs
    have hm₀S : m₀ ∈ S := S.min'_mem hs
    have hm₀I : X ≤ m₀ ∧ m₀ < 2 * X := mem_Ico.«mp» (mem_filter.«mp» hm₀S).1
    have hm₀d : M ∣ m₀ - 8 + i :=
      hcop.mul_dvd_of_dvd_of_dvd (mem_filter.«mp» hm₀S).2.1 (mem_filter.«mp» hm₀S).2.2
    let φ := fun m : ℕ => (m - m₀) / M
    have hXbound : X < (X / M + 1) * M := by
      have hdiv := Nat.«mod_add_div» X M
      have hmod := Nat.«mod_lt» X hM
      rw [Nat.add_mul, Nat.«one_mul», Nat.mul_comm (X / M)]
      omega
    have hsub : ∀ m ∈ S, φ m ∈ range (X / M + 1) := by
      intro m hm
      have hmI : X ≤ m ∧ m < 2 * X := mem_Ico.«mp» (mem_filter.«mp» hm).1
      have hle : m₀ ≤ m := S.min'_le m hm
      have hlt : m - m₀ < (X / M + 1) * M := by omega
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr hlt)
    have hinj : Set.InjOn φ S := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h₁I : X ≤ m₁ ∧ m₁ < 2 * X := mem_Ico.«mp» (mem_filter.«mp» hm₁).1
      have h₂I : X ≤ m₂ ∧ m₂ < 2 * X := mem_Ico.«mp» (mem_filter.«mp» hm₂).1
      have hle₁ : m₀ ≤ m₁ := S.min'_le m₁ hm₁
      have hle₂ : m₀ ≤ m₂ := S.min'_le m₂ hm₂
      have hd₁ : M ∣ m₁ - 8 + i :=
        hcop.mul_dvd_of_dvd_of_dvd (mem_filter.«mp» hm₁).2.1 (mem_filter.«mp» hm₁).2.2
      have hd₂ : M ∣ m₂ - 8 + i :=
        hcop.mul_dvd_of_dvd_of_dvd (mem_filter.«mp» hm₂).2.1 (mem_filter.«mp» hm₂).2.2
      obtain ⟨u₀, hu₀⟩ := hm₀d
      obtain ⟨u₁, hu₁⟩ := hd₁
      obtain ⟨u₂, hu₂⟩ := hd₂
      have hdiff₁ : m₁ - m₀ = M * (u₁ - u₀) := by
        have : m₁ - m₀ = (m₁ - 8 + i) - (m₀ - 8 + i) := by omega
        rw [this, hu₁, hu₀, ← Nat.mul_sub_left_distrib]
      have hdiff₂ : m₂ - m₀ = M * (u₂ - u₀) := by
        have : m₂ - m₀ = (m₂ - 8 + i) - (m₀ - 8 + i) := by omega
        rw [this, hu₂, hu₀, ← Nat.mul_sub_left_distrib]
      dsimp [φ] at heq
      rw [hdiff₁, hdiff₂, Nat.mul_div_right _ hM, Nat.mul_div_right _ hM] at heq
      have heq' : m₁ - m₀ = m₂ - m₀ := by rw [hdiff₁, hdiff₂, heq]
      omega
    simpa only [card_range] using Finset.card_le_card_of_injOn φ hsub hinj
  · rw [Finset.«not_nonempty_iff_eq_empty».«mp» hs]
    simp

private theorem weighted_pair_upper {X p q : ℕ} (hX : 8 ≤ X) (pp : p.Prime) (pq : q.Prime)
    (hne : p ≠ q) (hsize : p * q ≤ X) (i : ℕ) :
    (((Ico X (2 * X)).filter (fun m => p ∣ m - 8 + i ∧ q ∣ m - 8 + i)).card : ℚ) ≤
      2 * (X : ℚ) * (p : ℚ)⁻¹ * (q : ℚ)⁻¹ := by
  let S := (Ico X (2 * X)).filter (fun m => p ∣ m - 8 + i ∧ q ∣ m - 8 + i)
  change (S.card : ℚ) ≤ 2 * (X : ℚ) * (p : ℚ)⁻¹ * (q : ℚ)⁻¹
  have hc : S.card ≤ X / (p * q) + 1 := count_pair_upper hX pp pq hne i
  have hmul : S.card * (p * q) ≤ 2 * X := by
    calc S.card * (p * q)
        ≤ (X / (p * q) + 1) * (p * q) := Nat.mul_le_mul_right (p * q) hc
      _ = X / (p * q) * (p * q) + p * q := by rw [Nat.add_mul, Nat.«one_mul»]
      _ ≤ X + X := Nat.add_le_add (Nat.div_mul_le_self X (p * q)) hsize
      _ = 2 * X := (two_mul X).symm
  have hcast : (S.card : ℚ) * ((p : ℚ) * (q : ℚ)) ≤ 2 * (X : ℚ) := by exact_mod_cast hmul
  have hp0 : (0 : ℚ) < p := by exact_mod_cast pp.pos
  have hq0 : (0 : ℚ) < q := by exact_mod_cast pq.pos
  have hinv := mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ (p : ℚ)⁻¹ * (q : ℚ)⁻¹)
  have hne_p : (p : ℚ) ≠ 0 := hp0.«ne'»
  have hne_q : (q : ℚ) ≠ 0 := hq0.«ne'»
  have hlhs : (S.card : ℚ) * ((p : ℚ) * (q : ℚ)) * ((p : ℚ)⁻¹ * (q : ℚ)⁻¹) = (S.card : ℚ) := by
    field_simp
  linarith

private theorem single_pair_upper {t : ℕ} (ht : 2 ≤ t)
    {f : (Fin 18 × Fin 2) → ℕ}
    (hf : f ∈ Fintype.«piFinset» (fun j : (Fin 18 × Fin 2) =>
      (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)))
    (i : Fin 18) :
    (((Finset.Ico (t^6) (2*t^6)).filter
      (fun m => f (i,0) ∣ m-8+i.val ∧ f (i,1) ∣ m-8+i.val)).card : ℚ) ≤
      2 * (t : ℚ)^6 * ∏ l : Fin 2, (f (i, l) : ℚ)⁻¹ := by
  have hf' := Fintype.mem_piFinset.«mp» hf
  have h0 := mem_filter.«mp» (hf' (i, 0))
  have h1 := mem_filter.«mp» (hf' (i, 1))
  have hne : f (i, 0) ≠ f (i, 1) := by
    intro he
    have r0 := h0.2.2
    have r1 := h1.2.2
    rw [he] at r0
    change f (i, 1) % 37 = 2 * i.val + 0 + 1 at r0
    change f (i, 1) % 37 = 2 * i.val + 1 + 1 at r1
    omega
  have hsize : f (i, 0) * f (i, 1) ≤ t ^ 6 := by
    calc f (i, 0) * f (i, 1)
        ≤ t ^ 3 * t ^ 3 := Nat.mul_le_mul (mem_Ioc.«mp» h0.1).2 (mem_Ioc.«mp» h1.1).2
      _ = t ^ 6 := by ring
  have hlo : 8 ≤ t ^ 6 := by
    have h := Nat.pow_le_pow_left ht 6
    norm_num at h
    omega
  have hw := weighted_pair_upper hlo h0.2.1 h1.2.1 hne hsize i.val
  simpa only [Fin.«prod_univ_two», Nat.cast_pow, mul_assoc] using hw

private theorem localMass_upper {t : ℕ} (ht : 2 ≤ t) :
    let primes (t : ℕ) (j : (Fin 18 × Fin 2)) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
    let choices (t : ℕ) := Fintype.«piFinset» (primes t)
    let pair (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (i : Fin 18) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => f (i,0) ∣ m-8+i.val ∧ f (i,1) ∣ m-8+i.val)
    let localMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ∏ i : Fin 18, ((pair t f i).card : ℚ)
    let reciprocalMass (t : ℕ) : ℚ := ∑ f ∈ choices t, ∏ j, (f j : ℚ)⁻¹
    localMass t ≤ (2 : ℚ)^18 * ((t : ℚ)^6)^18 * reciprocalMass t := by
  intro primes choices pair localMass reciprocalMass
  dsimp only [localMass, reciprocalMass]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  have hp := Finset.«prod_le_prod» (s := (univ : Finset (Fin 18)))
    (f := fun i => ((pair t f i).card : ℚ))
    (g := fun i => 2 * (t : ℚ)^6 * ∏ l : Fin 2, (f (i, l) : ℚ)⁻¹)
    (fun _ _ => by positivity) (fun i _ => single_pair_upper ht hf i)
  simpa only [Finset.«prod_mul_distrib», Finset.«prod_const», Finset.card_univ,
    Fintype.card_fin, Fintype.«prod_prod_type», mul_assoc] using hp

private theorem reciprocalMass_factor (t : ℕ) :
    let primes (t : ℕ) (j : (Fin 18 × Fin 2)) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
    let choices (t : ℕ) := Fintype.«piFinset» (primes t)
    let pL (k : Fin 9 × Fin 2) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = 2*k.1.val + k.2.val + 1)
    let pR (k : Fin 9 × Fin 2) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = 2*k.1.val + k.2.val + 19)
    (∑ f ∈ choices t, ∏ j, (f j : ℚ)⁻¹) =
      (∑ g ∈ Fintype.«piFinset» pL, ∏ k, (g k : ℚ)⁻¹) *
      (∑ g ∈ Fintype.«piFinset» pR, ∏ k, (g k : ℚ)⁻¹) := by
  intro primes choices pL pR
  symm
  calc (∑ g ∈ Fintype.«piFinset» pL, ∏ k, (g k : ℚ)⁻¹) *
         (∑ g ∈ Fintype.«piFinset» pR, ∏ k, (g k : ℚ)⁻¹)
      = (∏ k : Fin 9 × Fin 2, ∑ p ∈ pL k, (p : ℚ)⁻¹) *
        (∏ k : Fin 9 × Fin 2, ∑ p ∈ pR k, (p : ℚ)⁻¹) := by
        simp only [prod_univ_sum]
    _ = ∏ j : Fin 18 × Fin 2, ∑ p ∈ primes t j, (p : ℚ)⁻¹ := by
        rw [Fintype.«prod_prod_type», Fintype.«prod_prod_type», Fintype.«prod_prod_type»]
        have hsplit := Fin.«prod_univ_add» (a := 9) (b := 9)
          (f := fun i : Fin (9 + 9) => ∏ x : Fin 2, ∑ p ∈ primes t (i, x), (p : ℚ)⁻¹)
        change _ = ∏ i : Fin (9 + 9), ∏ x : Fin 2, ∑ p ∈ primes t (i, x), (p : ℚ)⁻¹
        rw [hsplit]
        congr 1
    _ = ∑ f ∈ choices t, ∏ j, (f j : ℚ)⁻¹ := by
        dsimp only [choices]
        exact prod_univ_sum (primes t) (fun _ p => (p : ℚ)⁻¹)

private theorem halvesMass_factor {t : ℕ} (ht : 2 ≤ t) :
    let primes (t : ℕ) (j : (Fin 18 × Fin 2)) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
    let choices (t : ℕ) := Fintype.«piFinset» (primes t)
    let half (t : ℕ) (f : ((Fin 18 × Fin 2) → ℕ)) (b : Bool) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => ∀ j : (Fin 18 × Fin 2), decide (j.1.val < 9) = b → f j ∣ m-8+j.1.val)
    let pL (k : Fin 9 × Fin 2) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = 2*k.1.val + k.2.val + 1)
    let sL (g : Fin 9 × Fin 2 → ℕ) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => ∀ k : Fin 9 × Fin 2, g k ∣ m - 8 + k.1.val)
    let pR (k : Fin 9 × Fin 2) := (Finset.Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = 2*k.1.val + k.2.val + 19)
    let sR (g : Fin 9 × Fin 2 → ℕ) := (Finset.Ico (t^6) (2*t^6)).filter (fun m => ∀ k : Fin 9 × Fin 2, g k ∣ m + 1 + k.1.val)
    (∑ f ∈ choices t, ((half t f true).card : ℚ) * ((half t f false).card : ℚ)) =
      ((∑ g ∈ Fintype.«piFinset» pL, (sL g).card : ℕ) : ℚ) *
      ((∑ g ∈ Fintype.«piFinset» pR, (sR g).card : ℕ) : ℚ) := by
  intro primes choices half pL sL pR sR
  have hlo8 : 8 ≤ t ^ 6 := by
    have h := Nat.pow_le_pow_left ht 6
    norm_num at h
    omega
  have hpr : ∀ j : Fin 18 × Fin 2, ¬ j.1.val < 9 →
      primes t j = pR (⟨j.1.val - 9, by omega⟩, j.2) := by
    intro j hj
    ext p
    simp only [primes, pR, mem_filter]
    exact and_congr_right fun _ => and_congr_right fun _ => by omega
  have hrhs :
      ((∑ g ∈ Fintype.«piFinset» pL, (sL g).card : ℕ) : ℚ) *
      ((∑ g ∈ Fintype.«piFinset» pR, (sR g).card : ℕ) : ℚ) =
      (∑ g ∈ Fintype.«piFinset» pL, ((sL g).card : ℚ)) *
      (∑ g ∈ Fintype.«piFinset» pR, ((sR g).card : ℚ)) := by
    push_cast
    rfl
  rw [hrhs, Finset.sum_mul_sum, ← Finset.sum_product']
  dsimp only [choices]
  refine Finset.sum_bij
    (fun f _ => (fun k : Fin 9 × Fin 2 => f (Fin.castAdd 9 k.1, k.2),
                 fun k : Fin 9 × Fin 2 => f (Fin.«natAdd» 9 k.1, k.2)))
    ?_ ?_ ?_ ?_
  · intro f hf
    have hf' := Fintype.mem_piFinset.«mp» hf
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, Fintype.mem_piFinset.mpr fun k => ?_⟩
    · exact hf' (Fin.castAdd 9 k.1, k.2)
    · have hk := hf' (Fin.«natAdd» 9 k.1, k.2)
      have hv : (Fin.«natAdd» 9 k.1).val = 9 + k.1.val := Fin.val_natAdd 9 k.1
      have hnot : ¬ (Fin.«natAdd» 9 k.1, k.2).1.val < 9 := by dsimp; omega
      rw [hpr (Fin.«natAdd» 9 k.1, k.2) hnot] at hk
      have heq_k : (⟨(Fin.«natAdd» 9 k.1, k.2).1.val - 9, by omega⟩, k.2) = k :=
        Prod.ext (Fin.ext (by dsimp; omega)) rfl
      rwa [heq_k] at hk
  · intro f₁ _ f₂ _ heq
    have h1 := congrArg Prod.«fst» heq
    have h2 := congrArg Prod.snd heq
    funext ⟨j, l⟩
    by_cases hj : j.val < 9
    · exact congrFun h1 (⟨j.val, hj⟩, l)
    · let i9 : Fin 9 := ⟨j.val - 9, by omega⟩
      have hc := congrFun h2 (i9, l)
      dsimp at hc
      have hj_eq : (Fin.«natAdd» 9 i9, l) = (j, l) :=
        Prod.ext (Fin.ext (by dsimp [i9]; omega)) rfl
      rwa [hj_eq] at hc
  · intro p hp
    rcases mem_product.«mp» hp with ⟨hpL, hpR⟩
    have hpL' := Fintype.mem_piFinset.«mp» hpL
    have hpR' := Fintype.mem_piFinset.«mp» hpR
    let f : Fin 18 × Fin 2 → ℕ := fun j =>
      if hj : j.1.val < 9 then p.1 (⟨j.1.val, hj⟩, j.2)
      else p.2 (⟨j.1.val - 9, by omega⟩, j.2)
    refine ⟨f, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
    · by_cases hj : j.1.val < 9
      · simp only [f, dif_pos hj]
        exact hpL' (⟨j.1.val, hj⟩, j.2)
      · simp only [f, dif_neg hj, hpr j hj]
        exact hpR' (⟨j.1.val - 9, by omega⟩, j.2)
    · refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · have hk : (Fin.castAdd 9 k.1).val < 9 := k.1.«isLt»
        simp only [f, dif_pos hk]
        rfl
      · have hv : (Fin.«natAdd» 9 k.1).val = 9 + k.1.val := Fin.val_natAdd 9 k.1
        have hk : ¬ (Fin.«natAdd» 9 k.1).val < 9 := by omega
        simp only [f, dif_neg hk]
        exact congrArg p.2 (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  · intro f _
    have hL : half t f true = sL (fun k : Fin 9 × Fin 2 => f (Fin.castAdd 9 k.1, k.2)) := by
      ext m
      simp only [half, sL, mem_filter, mem_Ico, decide_eq_true_eq]
      refine ⟨fun ⟨hm, hd⟩ => ⟨hm, fun k => hd (Fin.castAdd 9 k.1, k.2) k.1.«isLt»⟩,
              fun ⟨hm, hd⟩ => ⟨hm, fun j hj => hd (⟨j.1.val, hj⟩, j.2)⟩⟩
    have hR : half t f false = sR (fun k : Fin 9 × Fin 2 => f (Fin.«natAdd» 9 k.1, k.2)) := by
      ext m
      simp only [half, sR, mem_filter, mem_Ico, decide_eq_false_iff_not, not_lt]
      refine ⟨fun ⟨hm, hd⟩ => ⟨hm, fun k => ?_⟩, fun ⟨hm, hd⟩ => ⟨hm, fun j hj => ?_⟩⟩
      · have hv : (Fin.«natAdd» 9 k.1).val = 9 + k.1.val := Fin.val_natAdd 9 k.1
        have hdk := hd (Fin.«natAdd» 9 k.1, k.2) (by dsimp; omega)
        have heq_m : m - 8 + (Fin.«natAdd» 9 k.1).val = m + 1 + k.1.val := by omega
        rwa [heq_m] at hdk
      · let i9 : Fin 9 := ⟨j.1.val - 9, by omega⟩
        have hdk := hd (i9, j.2)
        have hj_eq : (Fin.«natAdd» 9 i9, j.2) = j :=
          Prod.ext (Fin.ext (by dsimp [i9]; omega)) rfl
        have heq_m : m + 1 + i9.val = m - 8 + j.1.val := by dsimp [i9]; omega
        rw [hj_eq, heq_m] at hdk
        exact hdk
    rw [hL, hR]

private theorem combine_halves {X lm rm hm rL rR cL cR : ℚ} {C₁ C₂ : ℕ}
    (hX : 0 ≤ X)
    (b₁ : X * rL ≤ (C₁ : ℚ) * cL)
    (b₂ : X * rR ≤ (C₂ : ℚ) * cR)
    (hrR : 0 ≤ rR)
    (hcL : 0 ≤ cL)
    (hup : lm ≤ (2 : ℚ)^18 * X^18 * rm)
    (hrec : rm = rL * rR)
    (hhalves : hm = cL * cR) :
    lm ≤ ((2 ^ 18 * C₁ * C₂ : ℕ) : ℚ) * X^16 * hm := by
  have hmul : (X * rL) * (X * rR) ≤ ((C₁ : ℚ) * cL) * ((C₂ : ℚ) * cR) :=
    mul_le_mul b₁ b₂ (mul_nonneg hX hrR) (mul_nonneg (Nat.cast_nonneg C₁) hcL)
  have hcast : ((2 ^ 18 * C₁ * C₂ : ℕ) : ℚ) = (2 : ℚ)^18 * (C₁ : ℚ) * (C₂ : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast]
  calc lm
      ≤ (2 : ℚ)^18 * X^18 * rm := hup
    _ = (2 : ℚ)^18 * X^16 * ((X * rL) * (X * rR)) := by
        rw [hrec]
        ring
    _ ≤ (2 : ℚ)^18 * X^16 * (((C₁ : ℚ) * cL) * ((C₂ : ℚ) * cR)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (2 : ℚ)^18 * (C₁ : ℚ) * (C₂ : ℚ) * X^16 * (cL * cR) := by ring
    _ = (2 : ℚ)^18 * (C₁ : ℚ) * (C₂ : ℚ) * X^16 * hm := by
        rw [hhalves]

end

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨C₁, T₁, h₁⟩ ⟨C₂, T₂, h₂⟩
  refine ⟨2 ^ 18 * C₁ * C₂, max (max T₁ T₂) 2, ?_⟩
  intro t ht
  have ht2 : 2 ≤ t := by omega
  exact combine_halves (by positivity) (h₁ t (by omega)) (h₂ t (by omega))
    (Finset.sum_nonneg fun _ _ => Finset.«prod_nonneg» fun _ _ => by positivity)
    (Nat.cast_nonneg _)
    (localMass_upper ht2)
    (reciprocalMass_factor t)
    (halvesMass_factor ht2)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R2
