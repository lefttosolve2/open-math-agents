import OMAStatements.S_mo_454669

-- Problem: MathOverflow 454669 — Sylow subgroups are Dedekind
-- Upstream: statements/mo-454669.lean (declaration OMA.S_mo_454669.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

open scoped Pointwise

namespace MO454669Proof

lemma conj_smul_inf {G : Type*} [Group G] (g : G) (A B : Subgroup G) :
    MulAut.conj g • (A ⊓ B) = (MulAut.conj g • A) ⊓ (MulAut.conj g • B) := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]

lemma conj_smul_eq_self_of_mem_normalizer {G : Type*} [Group G] (H : Subgroup G) {g : G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) : MulAut.conj g • H = H := by
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
  rw [Subgroup.mem_normalizer_iff] at hg
  constructor
  · intro h
    have h1 : g⁻¹ * x * g ∈ H := by simpa [MulAut.conj_apply] using h
    have h2 := (hg (g⁻¹ * x * g)).mp h1
    simpa [mul_assoc] using h2
  · intro hx
    have hinv : g⁻¹ ∈ Subgroup.normalizer (H : Set G) := (Subgroup.normalizer (H : Set G)).inv_mem hg
    rw [Subgroup.mem_normalizer_iff] at hinv
    have h2 := (hinv x).mp hx
    simpa [MulAut.conj_apply, mul_assoc] using h2

lemma mem_normalizer_of_conj_smul_eq {G : Type*} [Group G] (H : Subgroup G) {g : G}
    (h : MulAut.conj g • H = H) : g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have hmem : MulAut.conj g x ∈ MulAut.conj g • H := Subgroup.smul_mem_pointwise_smul x _ _ hx
    rw [h] at hmem
    simpa [MulAut.conj_apply] using hmem
  · intro hgx
    rw [← h, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hgx
    simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hgx

end MO454669Proof

theorem OMA.solution : type_of% @OMA.S_mo_454669.main := by
  intro G _ _ hcond p _ P H hHP
  -- Key lemma: if H ≤ K ≤ N_G(H) and g ∈ N_G(K), then g ∈ N_G(H)
  have hkey : ∀ K : Subgroup G, H ≤ K → K ≤ Subgroup.normalizer (H : Set G) →
      ∀ g ∈ Subgroup.normalizer (K : Set G), g ∈ Subgroup.normalizer (H : Set G) := by
    intro K hHK hKnorm g hg
    obtain ⟨L, hL⟩ := hcond H K hHK
    obtain ⟨k1, hk1, h1⟩ := hL 1
    obtain ⟨k2, hk2, h2⟩ := hL g
    have hH1 : MulAut.conj k1 • H = H :=
      MO454669Proof.conj_smul_eq_self_of_mem_normalizer H (hKnorm hk1)
    have hH2 : MulAut.conj k2 • H = H :=
      MO454669Proof.conj_smul_eq_self_of_mem_normalizer H (hKnorm hk2)
    rw [hH1, map_one, one_smul] at h1
    rw [hH2] at h2
    have hKconj : MulAut.conj g • K = K :=
      MO454669Proof.conj_smul_eq_self_of_mem_normalizer K hg
    have hHconj : MulAut.conj g • H = H := by
      calc MulAut.conj g • H = MulAut.conj g • (K ⊓ L) := by rw [h1]
        _ = (MulAut.conj g • K) ⊓ (MulAut.conj g • L) := MO454669Proof.conj_smul_inf g K L
        _ = K ⊓ (MulAut.conj g • L) := by rw [hKconj]
        _ = H := h2
    exact MO454669Proof.mem_normalizer_of_conj_smul_eq H hHconj
  -- Set K = N_G(H) ⊓ P; show K = P using nilpotency of the finite p-group P
  let K : Subgroup G := Subgroup.normalizer (H : Set G) ⊓ (P : Subgroup G)
  have hHK : H ≤ K := le_inf Subgroup.le_normalizer hHP
  have hKP : K ≤ (P : Subgroup G) := inf_le_right
  have hKeqP : K = (P : Subgroup G) := by
    by_contra hne
    let Ksub : Subgroup P := K.subgroupOf (P : Subgroup G)
    have hKsub_lt : Ksub < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hne
      apply le_antisymm hKP
      intro x hxP
      have : (⟨x, hxP⟩ : P) ∈ Ksub := by rw [htop]; trivial
      exact this
    have : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hnorm_gt : Ksub < Subgroup.normalizer (Ksub : Set P) :=
      Group.normalizerCondition_of_isNilpotent Ksub hKsub_lt
    obtain ⟨⟨g, hgP⟩, hgNorm, hgNotK⟩ := SetLike.exists_of_lt hnorm_gt
    have hgKnorm : g ∈ Subgroup.normalizer (K : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hxK
        have hxP : x ∈ (P : Subgroup G) := hKP hxK
        have h1 : (⟨x, hxP⟩ : P) ∈ Ksub := hxK
        have h2 := (Subgroup.mem_normalizer_iff.mp hgNorm ⟨x, hxP⟩).mp h1
        exact h2
      · intro hgxK
        have hgxP : g * x * g⁻¹ ∈ (P : Subgroup G) := hKP hgxK
        have hxP : x ∈ (P : Subgroup G) := by
          have : g⁻¹ * (g * x * g⁻¹) * g ∈ (P : Subgroup G) :=
            P.mul_mem (P.mul_mem (P.inv_mem hgP) hgxP) hgP
          simpa [mul_assoc] using this
        have h1 : ⟨g, hgP⟩ * ⟨x, hxP⟩ * ⟨g, hgP⟩⁻¹ ∈ Ksub := hgxK
        have h2 := (Subgroup.mem_normalizer_iff.mp hgNorm ⟨x, hxP⟩).mpr h1
        exact h2
    have hgHnorm : g ∈ Subgroup.normalizer (H : Set G) := hkey K hHK inf_le_left g hgKnorm
    exact hgNotK ⟨hgHnorm, hgP⟩
  intro x hxP h hh
  have hxK : x ∈ K := hKeqP.symm ▸ hxP
  exact (Subgroup.mem_normalizer_iff.mp hxK.1 h).mp hh
