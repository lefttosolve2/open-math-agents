import OMAStatements.S_mo_383213
import Mathlib

namespace OMA.X_mo_383213

open OMA.S_mo_383213

abbrev GLQ (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℚ

/-- Linear polynomial whose value at `g` is the `ij` entry of `g * k - k' * g`. -/
noncomputable def lin {n : ℕ} (k k' : GLQ n) (ij : Fin n × Fin n) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  (∑ l : Fin n, MvPolynomial.X (ij.1, l) * MvPolynomial.C ((k : Matrix (Fin n) (Fin n) ℚ) l ij.2)) -
    ∑ l : Fin n, MvPolynomial.C ((k' : Matrix (Fin n) (Fin n) ℚ) ij.1 l) * MvPolynomial.X (l, ij.2)

theorem eval_lin {n : ℕ} (g k k' : GLQ n) (ij : Fin n × Fin n) :
    MvPolynomial.eval (fun ab : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) ab.1 ab.2) (lin k k' ij) =
      ((g : Matrix (Fin n) (Fin n) ℚ) * (k : Matrix (Fin n) (Fin n) ℚ) -
        (k' : Matrix (Fin n) (Fin n) ℚ) * (g : Matrix (Fin n) (Fin n) ℚ)) ij.1 ij.2 := by
  simp [lin, Matrix.mul_apply, Matrix.sub_apply]

theorem exists_conj_iff {n : ℕ} (K : Finset (GLQ n)) (g k : GLQ n) :
    (∃ k' ∈ K, g * k = k' * g) ↔
      ∀ c : K → Fin n × Fin n,
        MvPolynomial.eval (fun ab : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) ab.1 ab.2)
          (∏ k' ∈ K.attach, lin k k'.1 (c k')) = 0 := by
  constructor
  · rintro ⟨k₀, hk₀, h⟩ c
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_attach K ⟨k₀, hk₀⟩)
    rw [eval_lin]
    have h2 : (g : Matrix (Fin n) (Fin n) ℚ) * (k : Matrix (Fin n) (Fin n) ℚ) =
        (k₀ : Matrix (Fin n) (Fin n) ℚ) * (g : Matrix (Fin n) (Fin n) ℚ) := by
      rw [← Units.val_mul, ← Units.val_mul, h]
    rw [h2, sub_self]
    rfl
  · intro hc
    by_contra hne
    push_neg at hne
    have hex : ∀ k' : K, ∃ ij : Fin n × Fin n,
        ((g : Matrix (Fin n) (Fin n) ℚ) * (k : Matrix (Fin n) (Fin n) ℚ) -
          (k'.1 : Matrix (Fin n) (Fin n) ℚ) * (g : Matrix (Fin n) (Fin n) ℚ)) ij.1 ij.2 ≠ 0 := by
      intro k'
      by_contra hall
      push_neg at hall
      apply hne k'.1 k'.2
      apply Units.ext
      rw [Units.val_mul, Units.val_mul]
      ext i j
      have := hall (i, j)
      simpa [Matrix.sub_apply, sub_eq_zero] using this
    choose c hc' using hex
    have hz := hc c
    rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨k', _, hk'⟩ := hz
    rw [eval_lin] at hk'
    exact hc' k' hk'

theorem normalizer_iff {n : ℕ} (K : Set (GLQ n)) (hK : K.Finite) (g : GLQ n) :
    g ∈ Subgroup.normalizer K ↔ ∀ k ∈ K, ∃ k' ∈ K, g * k = k' * g := by
  rw [Subgroup.mem_set_normalizer_iff]
  constructor
  · intro h k hk
    exact ⟨g * k * g⁻¹, (h k).1 hk, by group⟩
  · intro h
    have hmaps : Set.MapsTo (fun m => g * m * g⁻¹) K K := by
      intro k hk
      obtain ⟨k', hk', e⟩ := h k hk
      have : g * k * g⁻¹ = k' := by rw [e]; group
      simpa [this] using hk'
    have hinj : Set.InjOn (fun m => g * m * g⁻¹) K := by
      intro a _ b _ e
      simpa using e
    have hbij := (hK.injOn_iff_bijOn_of_mapsTo hmaps).1 hinj
    intro m
    constructor
    · intro hm; exact hmaps hm
    · intro hm
      obtain ⟨k, hk, e⟩ := hbij.surjOn hm
      have : k = m := by simpa using e
      rw [← this]; exact hk

theorem algebraic_inf {n : ℕ} (G : Subgroup (GLQ n)) (hG : IsAlgebraicOverQ G)
    (K : Set (GLQ n)) (hK : K.Finite) : IsAlgebraicOverQ (G ⊓ Subgroup.normalizer K) := by
  obtain ⟨S, hS⟩ := hG
  classical
  let Kf : Finset (GLQ n) := hK.toFinset
  refine ⟨S ∪ {P | ∃ k ∈ K, ∃ c : Kf → Fin n × Fin n, P = ∏ k' ∈ Kf.attach, lin k k'.1 (c k')}, ?_⟩
  intro g
  rw [Subgroup.mem_inf, hS g, normalizer_iff K hK g]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    rcases hp with hp | ⟨k, hk, c, rfl⟩
    · exact h1 p hp
    · obtain ⟨k', hk', e⟩ := h2 k hk
      exact (exists_conj_iff Kf g k).1 ⟨k', by simpa [Kf] using hk', e⟩ c
  · intro h
    refine ⟨fun p hp => h p (Or.inl hp), ?_⟩
    intro k hk
    obtain ⟨k', hk', e⟩ := (exists_conj_iff Kf g k).2 (fun c => h _ (Or.inr ⟨k, hk, c, rfl⟩))
    exact ⟨k', by simpa [Kf] using hk', e⟩

theorem range_eq {Γ : Type} [Group Γ] {n : ℕ} (ι : Γ →* GLQ n) (hι : Function.Injective ι)
    (H : Subgroup Γ) :
    (ι.comp (Subgroup.normalizer (H : Set Γ)).subtype).range =
      ι.range ⊓ Subgroup.normalizer (ι '' (H : Set Γ)) := by
  ext y
  simp only [MonoidHom.mem_range, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
    Subgroup.mem_inf]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [Subgroup.mem_set_normalizer_iff] at hx ⊢
    intro m
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨x * h * x⁻¹, (hx h).1 hh, by simp⟩
    · rintro ⟨h', hh', e⟩
      refine ⟨x⁻¹ * h' * x, ?_, ?_⟩
      · have := (hx (x⁻¹ * h' * x)).2
        apply this
        simpa [mul_assoc] using hh'
      · simp only [map_mul, map_inv, e]
        group
  · rintro ⟨⟨x, rfl⟩, hx⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    rw [Subgroup.mem_set_normalizer_iff] at hx ⊢
    intro h
    constructor
    · intro hh
      obtain ⟨h'', hh'', e⟩ := (hx (ι h)).1 ⟨h, hh, rfl⟩
      have : x * h * x⁻¹ = h'' := hι (by simp [e])
      rw [this]; exact hh''
    · intro hh
      have h1 : ι x * ι h * (ι x)⁻¹ ∈ ι '' (H : Set Γ) := ⟨x * h * x⁻¹, hh, by simp⟩
      obtain ⟨h0, hh0, e⟩ := (hx (ι h)).2 h1
      have : h0 = h := hι e
      rw [← this]; exact hh0

end OMA.X_mo_383213

theorem OMA.solution : type_of% @OMA.S_mo_383213.main := by
  intro Γ _ hΓ H hH
  obtain ⟨n, G, hG, ι, hι, hrange, hcomm⟩ := hΓ
  have hK : (ι '' (H : Set Γ)).Finite := (Set.toFinite (H : Set Γ)).image ι
  refine ⟨n, G ⊓ Subgroup.normalizer (ι '' (H : Set Γ)),
    OMA.X_mo_383213.algebraic_inf G hG _ hK,
    ι.comp (Subgroup.normalizer (H : Set Γ)).subtype,
    hι.comp Subtype.val_injective, ?_, ?_⟩
  · rw [OMA.X_mo_383213.range_eq ι hι H]
    exact inf_le_inf_right _ hrange
  · rw [OMA.X_mo_383213.range_eq ι hι H]
    have e : G ⊓ Subgroup.normalizer (ι '' (H : Set Γ)) ⊓ OMA.S_mo_383213.intPoints n =
        (G ⊓ OMA.S_mo_383213.intPoints n) ⊓ Subgroup.normalizer (ι '' (H : Set Γ)) := by
      rw [inf_assoc, inf_comm (Subgroup.normalizer _), ← inf_assoc]
    rw [e]
    exact ⟨Subgroup.relIndex_inter_ne_zero hcomm.1 _, Subgroup.relIndex_inter_ne_zero hcomm.2 _⟩
