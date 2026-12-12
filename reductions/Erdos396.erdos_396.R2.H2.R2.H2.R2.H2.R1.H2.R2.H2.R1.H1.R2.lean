import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R2

def H1 : Prop := by
  classical
  exact
    ∀ k : ℕ, ∃ A : ℕ,
      ∀ C : ℕ, A ≤ C → ∀ M : ℕ, k + 1 < M →
        (∀ p : ℕ, p.Prime → p ∣ M → p ≤ 4 * (k + 1) * C) →
        ∀ T₀ : ℕ, ∃ T ≥ T₀,
          let V := (Finset.range T).filter fun t =>
            ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p → 4 * p ≤ M * T →
              ∀ i ≤ k,
                let n := M * (t + 1) - 1 - i
                p ∣ n → p ^ 2 ≤ 2 * n
          T < A * V.card

def H2 : Prop := by
  classical
  exact
    ∀ k A : ℕ, ∃ B D : ℕ,
      ∀ C : ℕ, B ≤ C → ∀ M : ℕ, k + 1 < M →
        (∀ p : ℕ, p.Prime → p ∣ M → p ≤ 4 * (k + 1) * C) →
        ∃ T₁ : ℕ, ∀ T ≥ T₁,
          let V := (Finset.range T).filter fun t =>
            ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p → 4 * p ≤ M * T →
              ∀ i ≤ k,
                let n := M * (t + 1) - 1 - i
                p ∣ n → p ^ 2 ≤ 2 * n
          let W := V.filter fun t =>
            ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p → 4 * p ≤ M * T →
              ∀ i ≤ k,
                let n := M * (t + 1) - 1 - i
                p ∣ n → p ^ 2 ≤ n → 2 * n < p ^ 3 →
                  p ^ 2 ≤ 2 * (n % p ^ 2)
          T < A * V.card → V.card ≤ D * W.card

def H3 : Prop := by
  classical
  exact
    ∀ k A : ℕ, ∃ B D : ℕ,
      ∀ C : ℕ, B ≤ C → ∀ M : ℕ, k + 1 < M →
        (∀ p : ℕ, p.Prime → p ∣ M → p ≤ 4 * (k + 1) * C) →
        ∃ T₁ : ℕ, ∀ T ≥ T₁,
          let V := (Finset.range T).filter fun t =>
            ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p → 4 * p ≤ M * T →
              ∀ i ≤ k,
                let n := M * (t + 1) - 1 - i
                p ∣ n → p ^ 2 ≤ 2 * n
          let W := V.filter fun t =>
            ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p → 4 * p ≤ M * T →
              ∀ i ≤ k,
                let n := M * (t + 1) - 1 - i
                p ∣ n → p ^ 2 ≤ n → 2 * n < p ^ 3 →
                  p ^ 2 ≤ 2 * (n % p ^ 2)
          T < A * W.card →
          ∃ S : Finset ℕ, S ⊆ W ∧ W.card ≤ D * S.card ∧
            ∀ t ∈ S, ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p →
              4 * p ≤ M * T → ∀ i ≤ k,
                let n := M * (t + 1) - 1 - i
                p ∣ n → p ^ 3 ≤ n → 2 * (n % p ^ 2) < p ^ 2 →
                (∀ e : ℕ, 3 ≤ e → n < p ^ e → 2 * n < p ^ e) →
                ∃ e : ℕ, 3 ≤ e ∧ p ^ e ≤ 2 * (n % p ^ e)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro h1 h2 h3 k
  obtain ⟨A, hlarge⟩ := h1 k
  obtain ⟨B, D, hmiddle⟩ := h2 k A
  obtain ⟨F, E, hdeep⟩ := h3 k (A * D)
  let C := A * D * E + A + B + F + 2
  have hAC : A ≤ C := by
    dsimp [C]
    omega
  have hBC : B ≤ C := by
    dsimp [C]
    omega
  have hFC : F ≤ C := by
    dsimp [C]
    omega
  have hADE : A * D * E ≤ C := by
    dsimp [C]
    omega
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    omega
  · intro M hkM hM T₀
    obtain ⟨T₁, hT₁⟩ := hmiddle C hBC M hkM hM
    obtain ⟨T₂, hT₂⟩ := hdeep C hFC M hkM hM
    obtain ⟨T, hT, hV⟩ :=
      hlarge C hAC M hkM hM (max T₀ (max T₁ T₂))
    have hT12 : max T₁ T₂ ≤ T := (le_max_right T₀ (max T₁ T₂)).trans hT
    let V := (Finset.range T).filter fun t =>
      ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p → 4 * p ≤ M * T →
        ∀ i ≤ k,
          let n := M * (t + 1) - 1 - i
          p ∣ n → p ^ 2 ≤ 2 * n
    let W := V.filter fun t =>
      ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p → 4 * p ≤ M * T →
        ∀ i ≤ k,
          let n := M * (t + 1) - 1 - i
          p ∣ n → p ^ 2 ≤ n → 2 * n < p ^ 3 →
            p ^ 2 ≤ 2 * (n % p ^ 2)
    have hVW : V.card ≤ D * W.card :=
      hT₁ T ((le_max_left T₁ T₂).trans hT12) hV
    have hW : T < (A * D) * W.card := by
      calc
        T < A * V.card := hV
        _ ≤ A * (D * W.card) := Nat.mul_le_mul_left A hVW
        _ = (A * D) * W.card := (Nat.mul_assoc A D W.card).symm
    obtain ⟨S, hSW, hWS, hhigher⟩ :=
      hT₂ T ((le_max_right T₁ T₂).trans hT12) hW
    have hdensity : T < C * S.card := by
      calc
        T < (A * D) * W.card := hW
        _ ≤ (A * D) * (E * S.card) := Nat.mul_le_mul_left (A * D) hWS
        _ = (A * D * E) * S.card := (Nat.mul_assoc (A * D) E S.card).symm
        _ ≤ C * S.card := Nat.mul_le_mul_right S.card hADE
    have memW {t : ℕ} (ht : t ∈ S) : t ∈ W := hSW ht
    have memV {t : ℕ} (ht : t ∈ S) : t ∈ V :=
      (Finset.mem_filter.mp (memW ht)).1
    refine ⟨T, (le_max_left T₀ (max T₁ T₂)).trans hT, S, ?_, hdensity, ?_⟩
    · intro t ht
      exact (Finset.mem_filter.mp (memV ht)).1
    · intro t ht p hp hcut hpT i hi hdiv
      let n := M * (t + 1) - 1 - i
      let q := n / p
      change p ∣ n at hdiv
      change (q < p ∧ p ≤ 2 * q) ∨
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)
      have hmul : p * q = n := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_cancel hdiv
      have carry (e : ℕ) (he : 2 ≤ e)
          (hres : p ^ e ≤ 2 * (n % p ^ e)) :
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j) := by
        cases e with
        | zero => omega
        | succ j =>
          refine ⟨j, by omega, ?_⟩
          have hscaled : p * p ^ j ≤ p * (2 * (q % p ^ j)) := by
            calc
              p * p ^ j = p ^ (j + 1) := (pow_succ' p j).symm
              _ ≤ 2 * (n % p ^ (j + 1)) := hres
              _ = 2 * (p * (q % p ^ j)) := by
                rw [pow_succ', ← hmul, Nat.mul_mod_mul_left]
              _ = p * (2 * (q % p ^ j)) := by ac_rfl
          exact le_of_not_gt fun hlt =>
            (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hlt hp.pos)
      apply Or.inr
      by_cases hleading : ∃ e : ℕ, 2 ≤ e ∧ n < p ^ e ∧ p ^ e ≤ 2 * n
      · obtain ⟨e, he, hn, hle⟩ := hleading
        exact carry e he (by simpa only [Nat.mod_eq_of_lt hn] using hle)
      · have hsize : p ^ 2 ≤ 2 * n :=
          (Finset.mem_filter.mp (memV ht)).2 p hp hcut hpT i hi hdiv
        have hsq : p ^ 2 ≤ n :=
          le_of_not_gt fun hn => hleading ⟨2, le_rfl, hn, hsize⟩
        by_cases hfirst : p ^ 2 ≤ 2 * (n % p ^ 2)
        · exact carry 2 le_rfl hfirst
        · have hcube : p ^ 3 ≤ n := by
            apply le_of_not_gt
            intro hn
            have hgap : 2 * n < p ^ 3 :=
              lt_of_not_ge fun hle => hleading ⟨3, by omega, hn, hle⟩
            exact hfirst
              ((Finset.mem_filter.mp (memW ht)).2 p hp hcut hpT i hi
                hdiv hsq hgap)
          have hgap : ∀ e : ℕ, 3 ≤ e → n < p ^ e → 2 * n < p ^ e := by
            intro e he hn
            exact lt_of_not_ge fun hle => hleading ⟨e, by omega, hn, hle⟩
          obtain ⟨e, he, hres⟩ :=
            hhigher t ht p hp hcut hpT i hi hdiv hcube (lt_of_not_ge hfirst) hgap
          exact carry e (by omega) hres

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R2
