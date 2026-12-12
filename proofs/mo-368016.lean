import OMAStatements.S_mo_368016
import Mathlib.Tactic.Abel

/- The crux is the following equality.
∀ {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) (m : ℕ),
  s ^ m = 1 → (m : E) ≠ 0 →
  LinearMap.ker (normOp s m) = LinearMap.range (s - 1).
The induction constructs a preimage under s - 1 of (n : E) • v - normOp s n v.
-/

open OMA.S_mo_368016

section

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

private theorem norm_mul_sub (s : V →ₗ[E] V) (n : ℕ) :
    normOp s n * (s - 1) = s ^ n - 1 := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    rw [normOp, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private theorem sub_mul_norm (s : V →ₗ[E] V) (n : ℕ) :
    (s - 1) * normOp s n = s ^ n - 1 := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    rw [normOp, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private theorem diff_preimage (s : V →ₗ[E] V) (v : V) (n : ℕ) :
    ∃ w, (s - 1) w = (n : E) • v - normOp s n v := by
  induction n with
  | zero => exact ⟨0, by simp [normOp]⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    have telescope : (s - 1) (normOp s n v) = (s ^ n) v - v := by
      simpa only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply] using
        LinearMap.congr_fun (sub_mul_norm s n) v
    refine ⟨w - normOp s n v, ?_⟩
    rw [map_sub, hw, telescope, normOp, LinearMap.add_apply, Nat.cast_succ, add_smul, one_smul]
    abel

private theorem norm_on_fixed (s : V →ₗ[E] V) (v : V) (hv : s v = v) (n : ℕ) :
    normOp s n v = (n : E) • v := by
  have power_fixed : ∀ k : ℕ, (s ^ k) v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hv]
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    rw [normOp, LinearMap.add_apply, ih, power_fixed, Nat.cast_succ, add_smul, one_smul]

private theorem ker_norm_eq_range_sub (s : V →ₗ[E] V) (m : ℕ)
    (hm : s ^ m = 1) (hn : (m : E) ≠ 0) :
    LinearMap.ker (normOp s m) = LinearMap.range (s - 1) := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    obtain ⟨w, hw⟩ := diff_preimage s v m
    refine ⟨(m : E)⁻¹ • w, ?_⟩
    rw [map_smul, hw, hv, sub_zero, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, norm_mul_sub, hm, sub_self]
    exact LinearMap.zero_apply _

private theorem mem_ker_sub_iff (s : V →ₗ[E] V) (v : V) :
    v ∈ LinearMap.ker (s - 1) ↔ s v = v := by
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

private theorem range_norm_eq_ker_sub (s : V →ₗ[E] V) (m : ℕ)
    (hm : s ^ m = 1) (hn : (m : E) ≠ 0) :
    LinearMap.range (normOp s m) = LinearMap.ker (s - 1) := by
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, sub_mul_norm, hm, sub_self]
    exact LinearMap.zero_apply _
  · intro v hv
    refine ⟨(m : E)⁻¹ • v, ?_⟩
    rw [map_smul, norm_on_fixed s v ((mem_ker_sub_iff s v).mp hv),
      smul_smul, inv_mul_cancel₀ hn, one_smul]

private theorem ker_range_compl (s : V →ₗ[E] V) (m : ℕ)
    (hm : s ^ m = 1) (hn : (m : E) ≠ 0) :
    IsCompl (LinearMap.ker (s - 1)) (LinearMap.range (s - 1)) := by
  have hker := ker_norm_eq_range_sub s m hm hn
  have hrange := range_norm_eq_ker_sub s m hm hn
  constructor
  · rw [Submodule.disjoint_def, ← hker]
    intro v hv hz
    have hsmul : (m : E) • v = 0 :=
      (norm_on_fixed s v ((mem_ker_sub_iff s v).mp hv) m).symm.trans (LinearMap.mem_ker.mp hz)
    exact (smul_eq_zero.mp hsmul).resolve_left hn
  · rw [codisjoint_iff]
    apply top_unique
    intro v _
    let u := (m : E)⁻¹ • normOp s m v
    have hu : u ∈ LinearMap.ker (s - 1) := by
      apply Submodule.smul_mem
      rw [← hrange]
      exact ⟨v, rfl⟩
    refine Submodule.mem_sup.mpr ⟨u, hu, v - u, ?_, by abel⟩
    rw [← hker, LinearMap.mem_ker, map_sub, norm_on_fixed s u ((mem_ker_sub_iff s u).mp hu),
      sub_eq_zero]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

private theorem tame_bijective (s : V →ₗ[E] V)
    (h : IsCompl (LinearMap.ker (s - 1)) (LinearMap.range (s - 1))) :
    Function.Bijective (tameH0ToH1 s) := by
  constructor
  · apply (injective_iff_map_eq_zero (tameH0ToH1 s)).mpr
    intro x hx
    apply Subtype.ext
    exact Submodule.disjoint_def.mp h.disjoint x x.property
      ((Submodule.Quotient.mk_eq_zero _).mp hx)
  · intro y
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (s - 1)) y
    have hv : v ∈ LinearMap.ker (s - 1) ⊔ LinearMap.range (s - 1) := by
      rw [h.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨⟨u, hu⟩, ?_⟩
    change (LinearMap.range (s - 1)).mkQ u = (LinearMap.range (s - 1)).mkQ (u + w)
    have hw0 : (LinearMap.range (s - 1)).mkQ w = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hw
    rw [map_add, hw0, add_zero]

private theorem intertwines (s F : V →ₗ[E] V) (q : ℕ)
    (hF : s.comp F = F.comp (s ^ q)) :
    (s - 1).comp F = (F.comp (normOp s q)).comp (s - 1) ∧
    ∀ v ∈ LinearMap.ker (s - 1),
      F v ∈ LinearMap.ker (s - 1) ∧
      (F.comp (normOp s q)) v = (q : E) • F v := by
  have hdiff : (s - 1).comp F = (F.comp (normOp s q)).comp (s - 1) := by
    change (s - 1) * F = (F * normOp s q) * (s - 1)
    change s * F = F * s ^ q at hF
    rw [mul_assoc, norm_mul_sub, sub_mul, one_mul, mul_sub, mul_one, hF]
  refine ⟨hdiff, ?_⟩
  intro v hv
  refine ⟨LinearMap.mem_ker.mpr ?_, ?_⟩
  · simpa only [LinearMap.comp_apply, LinearMap.mem_ker.mp hv, map_zero] using
      LinearMap.congr_fun hdiff v
  · rw [LinearMap.comp_apply, norm_on_fixed s v ((mem_ker_sub_iff s v).mp hv), map_smul]

end

theorem OMA.solution : type_of% @OMA.S_mo_368016.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E V _ _ _ s m hm hn
    have h := ker_range_compl s m hm hn
    exact ⟨h, tame_bijective s h, intertwines s⟩
  · intro E V _ _ _ s m hm
    constructor
    · intro k
      change cyclicDiff s m (k + 1) * cyclicDiff s m k = 0
      by_cases he : k % 2 = 0
      · have hn : (k + 1) % 2 ≠ 0 := by omega
        simp only [cyclicDiff, if_pos he, if_neg hn, norm_mul_sub, hm, sub_self]
      · have hn : (k + 1) % 2 = 0 := by omega
        simp only [cyclicDiff, if_neg he, if_pos hn, sub_mul_norm, hm, sub_self]
    · intro hn k hk
      by_cases he : k % 2 = 0
      · have hp : (k - 1) % 2 ≠ 0 := by omega
        simpa only [cyclicDiff, if_pos he, if_neg hp] using (range_norm_eq_ker_sub s m hm hn).symm
      · have hp : (k - 1) % 2 = 0 := by omega
        simpa only [cyclicDiff, if_neg he, if_pos hp] using ker_norm_eq_range_sub s m hm hn
  · intro E V _ _ _ _ m hm
    have all_zero (k : ℕ) : cyclicDiff (1 : V →ₗ[E] V) m k = 0 := by
      unfold cyclicDiff
      split
      · exact sub_self _
      · ext v
        simpa [hm] using (norm_on_fixed (1 : V →ₗ[E] V) v rfl m)
    refine ⟨all_zero, ?_⟩
    intro k _
    rw [all_zero, all_zero, LinearMap.range_zero, LinearMap.ker_zero]
    exact bot_lt_top
