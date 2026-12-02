import OMAStatements.S_mo_308706
import Mathlib

namespace OMA.S_mo_308706

private abbrev x0 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private abbrev a0 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private abbrev b0 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
private abbrev y0 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

private lemma pow4_eq_one_of_comm_involution {c : Equiv.Perm (Fin 4)}
    (hc : ∀ p : Equiv.Perm (Fin 4), p * c = c * p → p ^ 4 = 1)
    {g : Equiv.Perm (Fin 4)} (hxc : x0 * c = c * x0) (hgc : g * c = c * g) :
    g ∈ nilpotentizer x0 := by
  have hle : Subgroup.closure ({x0, g} : Set (Equiv.Perm (Fin 4))) ≤
      Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin 4))) := by
    rw [Subgroup.closure_le]
    intro p hp
    change p ∈ Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin 4)))
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rcases hp with rfl | rfl
    · exact hxc.symm
    · exact hgc.symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Subgroup.closure ({x0, g} : Set (Equiv.Perm (Fin 4)))) := by
    intro u
    refine ⟨2, ?_⟩
    apply Subtype.ext
    have hcomm : u.1 * c = c * u.1 :=
      (Subgroup.mem_centralizer_iff.mp (hle u.2) c (Set.mem_singleton c)).symm
    simpa using hc u.1 hcomm
  exact hp.isNilpotent

private lemma comm_x0_pow4 : ∀ p : Equiv.Perm (Fin 4), p * x0 = x0 * p → p ^ 4 = 1 := by
  intro p hp
  have hpair : ∀ i : Fin 4, p (x0 i) = x0 (p i) := fun i => by
    have := Equiv.Perm.congr_fun hp i
    simpa [Equiv.Perm.mul_apply] using this
  have h0 := hpair 0; have h2 := hpair 2
  have hx0 : x0 0 = 1 := by decide
  have hx1 : x0 1 = 0 := by decide
  have hx2 : x0 2 = 3 := by decide
  have hx3 : x0 3 = 2 := by decide
  rw [hx0] at h0; rw [hx2] at h2
  have hp2 : ∀ i : Fin 4, p (p i) = i ∨ p (p i) = x0 i := by
    have hinj := p.injective
    have hcases0 : p 0 = 0 ∨ p 0 = 1 ∨ p 0 = 2 ∨ p 0 = 3 := by
      have : (p 0 : ℕ) < 4 := (p 0).isLt; omega
    have hcases2 : p 2 = 0 ∨ p 2 = 1 ∨ p 2 = 2 ∨ p 2 = 3 := by
      have : (p 2 : ℕ) < 4 := (p 2).isLt; omega
    rcases hcases0 with hp0 | hp0 | hp0 | hp0 <;>
    · rw [hp0] at h0
      rcases hcases2 with hp2v | hp2v | hp2v | hp2v <;>
      · rw [hp2v] at h2
        have hne02 : p 0 ≠ p 2 := fun h => by have := hinj h; exact absurd this (by decide)
        have hne12 : p 1 ≠ p 2 := fun h => by have := hinj h; exact absurd this (by decide)
        first
        | (rw [hp0, hp2v] at hne02; exact absurd rfl hne02)
        | (rw [h0, hp2v] at hne12; exact absurd (by decide) hne12)
        | (intro i; fin_cases i <;> simp [hp0, hp2v, h0, h2, hx0, hx1, hx2, hx3])
  apply Equiv.Perm.ext
  intro i
  rw [show p ^ 4 = p * p * p * p by simp [pow_succ, mul_assoc]]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  rcases hp2 i with hi | hi
  · rw [hi, hi]
  · rw [hi, hpair, hpair, hi]
    have hx2' : ∀ j : Fin 4, x0 (x0 j) = j := by decide
    exact hx2' i

private lemma comm_y0_pow4 : ∀ p : Equiv.Perm (Fin 4), p * y0 = y0 * p → p ^ 4 = 1 := by
  intro p hp
  have hconj : ∃ σ : Equiv.Perm (Fin 4), σ * y0 * σ⁻¹ = x0 :=
    ⟨Equiv.swap 1 2, by ext i; fin_cases i <;> decide⟩
  obtain ⟨σ, hσ⟩ := hconj
  have hq : (σ * p * σ⁻¹) * x0 = x0 * (σ * p * σ⁻¹) := by
    rw [← hσ]
    calc σ * p * σ⁻¹ * (σ * y0 * σ⁻¹) = σ * (p * y0) * σ⁻¹ := by group
      _ = σ * (y0 * p) * σ⁻¹ := by rw [hp]
      _ = σ * y0 * σ⁻¹ * (σ * p * σ⁻¹) := by group
  have hq4 := comm_x0_pow4 (σ * p * σ⁻¹) hq
  rw [conj_pow] at hq4
  calc p ^ 4 = σ⁻¹ * (σ * p ^ 4 * σ⁻¹) * σ := by group
    _ = σ⁻¹ * 1 * σ := by rw [hq4]
    _ = 1 := by group

private lemma a0_mem : a0 ∈ nilpotentizer x0 :=
  pow4_eq_one_of_comm_involution comm_x0_pow4 rfl (by ext i; fin_cases i <;> decide)

private lemma b0_mem : b0 ∈ nilpotentizer x0 :=
  pow4_eq_one_of_comm_involution comm_y0_pow4
    (by ext i; fin_cases i <;> decide)
    (by ext i; fin_cases i <;> decide)

private lemma ab0_not_mem : a0 * b0 ∉ nilpotentizer x0 := by
  intro hnil
  let K := Subgroup.closure ({x0, a0 * b0} : Set (Equiv.Perm (Fin 4)))
  let g : K := ⟨a0 * b0, Subgroup.subset_closure (by simp)⟩
  let u : K := ⟨x0, Subgroup.subset_closure (by simp)⟩
  let w : K := g * u * g⁻¹
  let v : K := g * w * g⁻¹
  have hcomm_gu : g * u * g⁻¹ * u⁻¹ = v := by
    apply Subtype.ext; ext i; fin_cases i <;> decide
  have hcomm_gw : g * w * g⁻¹ * w⁻¹ = u := by
    apply Subtype.ext; ext i; fin_cases i <;> decide
  have hcomm_gv : g * v * g⁻¹ * v⁻¹ = w := by
    apply Subtype.ext; ext i; fin_cases i <;> decide
  have hlcs : ∀ n : ℕ, u ∈ (⊤ : Subgroup K).lowerCentralSeries n ∧
      v ∈ (⊤ : Subgroup K).lowerCentralSeries n ∧
      w ∈ (⊤ : Subgroup K).lowerCentralSeries n := by
    intro n
    induction n with
    | zero => simp [Subgroup.lowerCentralSeries_zero]
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      refine ⟨?_, ?_, ?_⟩
      · have hmem := Subgroup.commutator_mem_commutator ih.2.2 (Subgroup.mem_top g)
        have hinv : (w * g * w⁻¹ * g⁻¹)⁻¹ = u := by
          rw [← hcomm_gw]; group
        rw [← hinv]
        exact Subgroup.inv_mem _ hmem
      · have hmem := Subgroup.commutator_mem_commutator ih.1 (Subgroup.mem_top g)
        have hinv : (u * g * u⁻¹ * g⁻¹)⁻¹ = v := by
          rw [← hcomm_gu]; group
        rw [← hinv]
        exact Subgroup.inv_mem _ hmem
      · have hmem := Subgroup.commutator_mem_commutator ih.2.1 (Subgroup.mem_top g)
        have hinv : (v * g * v⁻¹ * g⁻¹)⁻¹ = w := by
          rw [← hcomm_gv]; group
        rw [← hinv]
        exact Subgroup.inv_mem _ hmem
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have hu_mem : u ∈ (⊥ : Subgroup K) := hn ▸ (hlcs n).1
  rw [Subgroup.mem_bot] at hu_mem
  have hx1 : x0 = 1 := congrArg Subtype.val hu_mem
  have h01 : x0 0 = 1 := by decide
  rw [hx1] at h01
  exact absurd h01 (by decide)

lemma solution_aux :
    ¬ ∃ H : Subgroup (Equiv.Perm (Fin 4)),
      (H : Set (Equiv.Perm (Fin 4))) = nilpotentizer (Equiv.swap 0 1 * Equiv.swap 2 3) := by
  rintro ⟨H, hH⟩
  have ha : a0 ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact a0_mem
  have hb : b0 ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact b0_mem
  have hab : a0 * b0 ∈ H := H.mul_mem ha hb
  rw [← SetLike.mem_coe, hH] at hab
  exact ab0_not_mem hab

end OMA.S_mo_308706

theorem OMA.solution : type_of% @OMA.S_mo_308706.main := OMA.S_mo_308706.solution_aux
