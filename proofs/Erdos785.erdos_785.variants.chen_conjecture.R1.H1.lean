import OMAReductions.R_Erdos785_erdos_785_variants_chen_conjecture_R1

open Filter

theorem OMA.solution : OMA.R_Erdos785_erdos_785_variants_chen_conjecture_R1.H1 := by
  unfold OMA.R_Erdos785_erdos_785_variants_chen_conjecture_R1.H1
  intro hH2 A B hA hB h0A h0B hcomp hlim
  have h1 : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ B, a + b = n := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hcomp
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hN₀ n hn)
    exact ⟨a, ha, b, hb, hab⟩
  obtain ⟨r, hLr, hr⟩ := EReal.lt_iff_exists_real_btwn.mp hlim
  have hr' : r < 3 / 2 := EReal.coe_lt_coe_iff.mp hr
  have hev := Filter.eventually_lt_of_limsup_lt hLr
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 3 / 2 - r by linarith)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hq : 1 < (3 / 2 - r) * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hkpos] at hk; linarith
  have h2 : ∃ q X₀ : ℕ, 0 < q ∧ ∀ x ≥ X₀,
      2 * q * (Erdos785.counting A x * Erdos785.counting B x) ≤ (3 * q - 1) * x := by
    refine ⟨k + 1, max X₁ 1, by omega, fun x hx => ?_⟩
    have hx1 : X₁ ≤ x := le_of_max_le_left hx
    have hxpos' : 1 ≤ x := le_of_max_le_right hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos'
    have hlt := hX₁ x hx1
    have hlt' : ((Erdos785.counting A x : ℝ) * (Erdos785.counting B x : ℝ)) / (x : ℝ) < r :=
      EReal.coe_lt_coe_iff.mp hlt
    have hP : (Erdos785.counting A x : ℝ) * (Erdos785.counting B x : ℝ) < r * (x : ℝ) :=
      (div_lt_iff₀ hxpos).mp hlt'
    have e : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [e]
    have a1 := mul_lt_mul_of_pos_left hP (show (0 : ℝ) < 2 * ((k : ℝ) + 1) by positivity)
    have b1 := mul_lt_mul_of_pos_right hq hxpos
    have hR : 2 * ((k : ℝ) + 1) * ((Erdos785.counting A x : ℝ) * (Erdos785.counting B x : ℝ))
        ≤ (3 * (k : ℝ) + 2) * (x : ℝ) := by
      nlinarith [a1, b1]
    exact_mod_cast hR
  have hM := hH2 A B hA hB h0A h0B h1 h2
  rw [tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := hM ⌈b⌉₊
  filter_upwards [eventually_ge_atTop N] with x hx
  have h := hN x hx
  have c : (x : ℝ) + (⌈b⌉₊ : ℝ) ≤ (Erdos785.counting A x : ℝ) * (Erdos785.counting B x : ℝ) := by
    exact_mod_cast h
  linarith [Nat.le_ceil b]
