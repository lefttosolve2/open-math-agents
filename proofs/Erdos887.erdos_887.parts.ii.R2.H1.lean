import OMAReductions.R_Erdos887_erdos_887_parts_ii_R2

/-!
# Step `Erdos887.erdos_887.parts.ii.R2.H1`

Combinatorial (fixed-offset pigeonhole) half of reduction `R2` for Erdős 887 (ii).

Every divisor `d` in the window `(⌊√n⌋, ⌈√n + C n^{1/4}⌉]` satisfies
`d + n/d - 2√n = (d - √n)²/d < C²`, and `d ↦ d + n/d` is strictly increasing
above `√n`.  So whenever the window holds more than six divisors, seven
divisor sums lie in an interval of length `C²`: a finite pigeonhole fixes the
seven offsets along an infinite sequence of `n`, and the base offset becomes
the common `h`.

Credit: @MBimrose
-/

open Filter Finset Real
open scoped Nat

namespace E887R2H1

/-- The divisor window of Erdős 887 at scale `C` and level `n`. -/
noncomputable def S (C : ℝ) (n : ℕ) : Finset ℕ :=
  (Ioo ⌊√(n : ℝ)⌋₊ ⌈√(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊).filter (fun d => d ∣ n)

/-- A member of the window is strictly larger than `√n`. -/
theorem sqrt_lt_of_mem {C : ℝ} {n d : ℕ} (hd : d ∈ S C n) : √(n : ℝ) < (d : ℝ) := by
  have hmem : d ∈ Ioo ⌊√(n : ℝ)⌋₊ ⌈√(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ :=
    (Finset.mem_filter.mp hd).1
  have hlt : ⌊√(n : ℝ)⌋₊ < d := (Finset.mem_Ioo.mp hmem).1
  have h₁ : √(n : ℝ) < ((⌊√(n : ℝ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ : ((⌊√(n : ℝ)⌋₊ : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  linarith

theorem lt_sqrt_add_of_mem {C : ℝ} {n d : ℕ} (hd : d ∈ S C n) :
    (d : ℝ) < √(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hmem : d ∈ Ioo ⌊√(n : ℝ)⌋₊ ⌈√(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ :=
    (Finset.mem_filter.mp hd).1
  have hlt : d < ⌈√(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ := (Finset.mem_Ioo.mp hmem).2
  exact Nat.lt_ceil.mp hlt

theorem sum_eq {n d : ℕ} (hd : d ∣ n) (hd0 : 0 < d) :
    ((d + n / d : ℕ) : ℝ) = 2 * √(n : ℝ) + ((d : ℝ) - √(n : ℝ)) ^ 2 / d := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hnd : ((n / d : ℕ) : ℝ) = (n : ℝ) / d := Nat.cast_div hd hdR
  have hdn : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
    rw [hnd, mul_div_cancel₀ _ hdR]
  have hsqrt : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hcast : ((d + n / d : ℕ) : ℝ) = (d : ℝ) + (n : ℝ) / d := by
    push_cast [hnd]; ring
  rw [hcast]
  field_simp
  nlinarith [hsqrt]

/-- On the window (and for `C > 0`) the excess over `2√n` is `< C²`. -/
theorem excess_lt {C : ℝ} (hC : 0 < C) {n d : ℕ}
    (hlo : √(n : ℝ) < (d : ℝ))
    (hhi : (d : ℝ) < √(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)) :
    ((d : ℝ) - √(n : ℝ)) ^ 2 / d < C ^ 2 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hlo
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hquarter : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = √(n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul hnnonneg]
    norm_num
    rw [Real.rpow_div_two_eq_sqrt (r := 1) hnnonneg]
    simp
  have hC4 : (0 : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 4) :=
    mul_nonneg hC.le (Real.rpow_nonneg hnnonneg _)
  have hlt : (d : ℝ) - √(n : ℝ) < C * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have hsq : ((d : ℝ) - √(n : ℝ)) ^ 2 < C ^ 2 * √(n : ℝ) := by
    have h1 : ((d : ℝ) - √(n : ℝ)) ^ 2
        < (C * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
      pow_lt_pow_left₀ hlt (by linarith [Real.sqrt_nonneg (n : ℝ)]) (n := 2) (by norm_num)
    rwa [mul_pow, hquarter] at h1
  rw [div_lt_iff₀ hdpos]
  have h2 : C ^ 2 * √(n : ℝ) < C ^ 2 * (d : ℝ) :=
    mul_lt_mul_of_pos_left hlo (by positivity)
  linarith

theorem sum_lt {n d d' : ℕ} (hd : d ∣ n) (hd' : d' ∣ n)
    (hlo : √(n : ℝ) < (d : ℝ)) (h : d < d') :
    d + n / d < d' + n / d' := by
  have hs : (0 : ℝ) ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hR : (d : ℝ) < (d' : ℝ) := by exact_mod_cast h
  have hdR : (0 : ℝ) < (d : ℝ) := lt_of_le_of_lt hs hlo
  have hd'R : (0 : ℝ) < (d' : ℝ) := lt_trans hdR hR
  have hprod : (n : ℝ) < (d : ℝ) * (d' : ℝ) := by
    have hmul : (√(n : ℝ)) ^ 2 < (d : ℝ) * (d' : ℝ) := by
      nlinarith [mul_lt_mul'' hlo (lt_trans hlo hR) hs hs]
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at hmul
  have hreal : (d : ℝ) + (n / d : ℕ) < (d' : ℝ) + (n / d' : ℕ) := by
    rw [Nat.cast_div hd hdR.ne', Nat.cast_div hd' hd'R.ne']
    have hdiff : (0 : ℝ) < (d' : ℝ) - (d : ℝ) := by linarith
    have hkey : (n : ℝ) / (d : ℝ) - (n : ℝ) / (d' : ℝ)
        = (n : ℝ) * ((d' : ℝ) - (d : ℝ)) / ((d : ℝ) * (d' : ℝ)) := by
      field_simp
    have hlt : (n : ℝ) * ((d' : ℝ) - (d : ℝ)) / ((d : ℝ) * (d' : ℝ))
        < (d' : ℝ) - (d : ℝ) := by
      rw [div_lt_iff₀ (mul_pos hdR hd'R)]
      nlinarith [mul_pos (sub_pos.mpr hprod) hdiff]
    linarith
  exact_mod_cast hreal

theorem exists_seven {C : ℝ} {n : ℕ} (h : 6 < (S C n).card) :
    ∃ d : Fin 7 → ℕ, StrictMono d ∧ ∀ i, d i ∈ S C n := by
  have h7 : 7 ≤ (S C n).card := h
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h7
  refine ⟨t.orderEmbOfFin ht, (t.orderEmbOfFin ht).strictMono, fun i => hts ?_⟩
  exact Finset.orderEmbOfFin_mem t ht i

/-- Finite pigeonhole: if `p` holds frequently and each `p x` exhibits some
`b ∈ F` with `q x b`, then one single `b ∈ F` works frequently. -/
theorem frequently_exists_of_finite {α β : Type*} {l : Filter α} {p : α → Prop}
    {q : α → β → Prop} {F : Set β} (hF : F.Finite)
    (hq : ∀ x, p x → ∃ b ∈ F, q x b) (hp : ∃ᶠ x in l, p x) :
    ∃ b ∈ F, ∃ᶠ x in l, q x b := by
  by_contra h
  push Not at h
  have hev : ∀ᶠ x in l, ∀ b ∈ F, ¬ q x b := by
    rw [Set.Finite.eventually_all hF]
    exact h
  obtain ⟨x, hpx, hxq⟩ := (hp.and_eventually hev).exists
  obtain ⟨b, hbF, hqxb⟩ := hq x hpx
  exact hxq b hbF hqxb

/-- `H1`: the combinatorial half of reduction `R2`. -/
theorem H1_proof : OMA.R_Erdos887_erdos_887_parts_ii_R2.H1 := by
  intro C hC hmany
  set M : ℕ := ⌈C ^ 2⌉₊ with hM
  set F : Set (Fin 7 → ℕ) := {z | (∀ i, z i < M + 1) ∧ StrictMono z} with hF
  have hFfin : F.Finite := by
    refine (Set.Finite.pi' (t := fun _ : Fin 7 => Set.Iio (M + 1))
      (fun _ => Set.finite_Iio (M + 1))).subset ?_
    intro z hz i
    exact hz.1 i
  have key : ∀ n : ℕ, 6 < (S C n).card →
      ∃ z ∈ F, ∃ h : ℕ, ∀ i, ∃ d e : ℕ, n = d * e ∧ d + e = h + z i := by
    intro n hn
    obtain ⟨d, hdMono, hdMem⟩ := exists_seven (C := C) hn
    have hlo : ∀ i, √(n : ℝ) < (d i : ℝ) := fun i => sqrt_lt_of_mem (hdMem i)
    have hhi : ∀ i, (d i : ℝ) < √(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4) :=
      fun i => lt_sqrt_add_of_mem (hdMem i)
    have hdvd : ∀ i, d i ∣ n := fun i => (Finset.mem_filter.mp (hdMem i)).2
    have hpos : ∀ i, 0 < d i := by
      intro i
      have h1 : (0 : ℝ) < (d i : ℝ) :=
        lt_of_le_of_lt (Real.sqrt_nonneg (n : ℝ)) (hlo i)
      exact_mod_cast h1
    set s : Fin 7 → ℕ := fun i => d i + n / d i with hs
    have hsMono : StrictMono s := by
      intro i j hij
      exact sum_lt (hdvd i) (hdvd j) (hlo i) (hdMono hij)
    have hs_ge : ∀ i, 2 * √(n : ℝ) ≤ (s i : ℝ) := by
      intro i
      rw [hs]
      rw [sum_eq (hdvd i) (hpos i)]
      have h0 : 0 ≤ ((d i : ℝ) - √(n : ℝ)) ^ 2 / (d i : ℝ) := by positivity
      linarith
    have hs_lt : ∀ i, (s i : ℝ) < 2 * √(n : ℝ) + C ^ 2 := by
      intro i
      rw [hs]
      rw [sum_eq (hdvd i) (hpos i)]
      have h0 := excess_lt (C := C) hC (hlo i) (hhi i)
      linarith
    set z : Fin 7 → ℕ := fun i => s i - s 0 with hz
    refine ⟨z, ?_, s 0, ?_⟩
    · have hzle : ∀ i, z i < M + 1 := by
        intro i
        have h1 : (z i : ℝ) = (s i : ℝ) - (s 0 : ℝ) := by
          rw [hz]
          exact Nat.cast_sub (hsMono.monotone (Fin.zero_le i))
        have h2 : (z i : ℝ) < C ^ 2 := by
          rw [h1]
          linarith [hs_lt i, hs_ge 0]
        have h3 : C ^ 2 ≤ (M : ℝ) := by
          rw [hM]
          exact Nat.le_ceil (C ^ 2)
        have h4 : (z i : ℝ) < (M : ℝ) + 1 := by linarith
        exact_mod_cast h4
      refine ⟨fun i => ?_, ?_⟩
      · simpa using hzle i
      · intro i j hij
        have hlt : s i < s j := hsMono hij
        exact Nat.sub_lt_sub_right (hsMono.monotone (Fin.zero_le i)) hlt
    · intro i
      refine ⟨d i, n / d i, ?_, ?_⟩
      · exact (Nat.mul_div_cancel' (hdvd i)).symm
      · have h : z i = s i - s 0 := rfl
        rw [h, hs]
        exact (Nat.add_sub_of_le (hsMono.monotone (Fin.zero_le i))).symm
  obtain ⟨z, hzF, hzfreq⟩ := frequently_exists_of_finite hFfin key hmany
  exact ⟨z, hzF.2, hzfreq⟩

end E887R2H1

theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R2.H1 :=
  E887R2H1.H1_proof
