import OMAStatements.S_mo_482500

-- Credit: @faddat

namespace OMA.Aux482500

abbrev R : Type := ℕ → ℤ

/-- pairs of integer sequences that eventually agree -/
def A : Subring (R × R) where
  carrier := {p | ∃ N : ℕ, ∀ n, N ≤ n → p.1 n = p.2 n}
  mul_mem' := by
    rintro p q ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun n hn => ?_⟩
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    rw [hN n (le_trans (le_max_left _ _) hn), hN' n (le_trans (le_max_right _ _) hn)]
  one_mem' := ⟨0, fun n _ => rfl⟩
  add_mem' := by
    rintro p q ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun n hn => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [hN n (le_trans (le_max_left _ _) hn), hN' n (le_trans (le_max_right _ _) hn)]
  zero_mem' := ⟨0, fun n _ => rfl⟩
  neg_mem' := by
    rintro p ⟨N, hN⟩
    exact ⟨N, fun n hn => by simp [hN n hn]⟩

noncomputable instance instMod : Module A R :=
  Module.compHom R ((RingHom.fst R R).comp A.subtype)

theorem smul_def (a : A) (m : R) : a • m = a.1.1 * m := rfl

def diag (x : R) : A := ⟨(x, x), ⟨0, fun _ _ => rfl⟩⟩

def zel (n : ℕ) : A := ⟨(0, Pi.single n 1), ⟨n + 1, fun k hk => by
  have : k ≠ n := by omega
  simp [this]⟩⟩

def e (n : ℕ) : R →ₗ[A] A where
  toFun m := ⟨(m * Pi.single n 1, 0), ⟨n + 1, fun k hk => by
    have : k ≠ n := by omega
    simp [this]⟩⟩
  map_add' x y := by
    apply Subtype.ext; apply Prod.ext
    · simp [add_mul]
    · simp
  map_smul' a x := by
    apply Subtype.ext; apply Prod.ext
    · simp [smul_def, mul_assoc]
    · simp

theorem phi_eq (φ : R →ₗ[A] A) (x : R) : φ x = diag x * φ 1 := by
  have hx : x = diag x • (1 : R) := by simp [smul_def, diag]
  conv_lhs => rw [hx]
  rw [map_smul, smul_eq_mul]

theorem snd_zero (φ : R →ₗ[A] A) (x : R) (n : ℕ) : (φ x).1.2 n = 0 := by
  have h0 : zel n • x = 0 := by simp [smul_def, zel]
  have h1 : zel n * φ x = 0 := by rw [← smul_eq_mul, ← map_smul, h0, map_zero]
  have h2 := congrArg (fun a : A => a.1.2 n) h1
  simpa [zel] using h2

theorem snd_zero' (Ψ : Module.Dual A (Module.Dual A R)) (φ : Module.Dual A R) (n : ℕ) :
    (Ψ φ).1.2 n = 0 := by
  have h0 : zel n • φ = 0 := by
    apply LinearMap.ext; intro x
    apply Subtype.ext; apply Prod.ext
    · funext k; simp [zel]
    · funext k; simp [zel, snd_zero φ x k]
  have h1 : zel n * Ψ φ = 0 := by rw [← smul_eq_mul, ← map_smul, h0, map_zero]
  have h2 := congrArg (fun a : A => a.1.2 n) h1
  simpa [zel] using h2

theorem finM : Module.Finite A R := by
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton A R (1 : R)) ?_
  intro m
  exact ⟨diag m, by simp [LinearMap.toSpanSingleton_apply, smul_def, diag]⟩

theorem bij : Function.Bijective (Module.Dual.eval A R) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro m hm
    funext n
    have h := LinearMap.congr_fun hm (e n)
    have h2 := congrArg (fun a : A => a.1.1 n) h
    simpa [Module.Dual.eval_apply, e] using h2
  · intro Ψ
    refine ⟨fun n => (Ψ (e n)).1.1 n, ?_⟩
    apply LinearMap.ext; intro φ
    rw [Module.Dual.eval_apply]
    apply Subtype.ext; apply Prod.ext
    · funext n
      have hφ : (φ (fun n => (Ψ (e n)).1.1 n)).1.1 n = (Ψ (e n)).1.1 n * (φ 1).1.1 n := by
        rw [phi_eq φ]; simp [diag]
      have key : diag (Pi.single n 1) • φ = diag (fun _ => (φ 1).1.1 n) • e n := by
        apply LinearMap.ext; intro x
        apply Subtype.ext; apply Prod.ext
        · funext k
          rw [LinearMap.smul_apply, LinearMap.smul_apply, phi_eq φ x]
          by_cases hk : k = n
          · subst hk; simp [diag, e]; ring
          · simp [diag, e, hk]
        · funext k
          simp [diag, e, snd_zero φ x k]
      have h1 : diag (Pi.single n 1) * Ψ φ = diag (fun _ => (φ 1).1.1 n) * Ψ (e n) := by
        rw [← smul_eq_mul, ← map_smul, key, map_smul, smul_eq_mul]
      have h2 := congrArg (fun a : A => a.1.1 n) h1
      simp [diag] at h2
      rw [hφ, h2]; ring
    · funext n
      rw [snd_zero φ _ n]; exact (snd_zero' Ψ φ n).symm

theorem notFin : ¬ Module.Finite A (Module.Dual A R) := by
  intro hfin
  obtain ⟨S, hS, hspan⟩ := Submodule.fg_def.mp hfin.fg_top
  have hev : ∀ φ : Module.Dual A R, ∃ N : ℕ, ∀ n, N ≤ n → (φ 1).1.1 n = 0 := by
    intro φ
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n, N ≤ n → (φ 1).1.1 n = (φ 1).1.2 n := (φ 1).2
    exact ⟨N, fun n hn => by rw [hN n hn]; exact snd_zero φ 1 n⟩
  choose Nf hNf using hev
  obtain ⟨B, hB⟩ := (hS.image Nf).bddAbove
  let T : Submodule A (Module.Dual A R) :=
    { carrier := {φ | ∀ n, B ≤ n → (φ 1).1.1 n = 0}
      add_mem' := by
        intro φ ψ hφ hψ n hn
        simp [hφ n hn, hψ n hn]
      zero_mem' := by intro n hn; simp
      smul_mem' := by
        intro a φ hφ n hn
        simp [hφ n hn] }
  have hT : Submodule.span A S ≤ T := Submodule.span_le.mpr (fun φ hφ n hn =>
    hNf φ n (le_trans (hB ⟨φ, hφ, rfl⟩) hn))
  have hmem : e B ∈ T := by
    apply hT; rw [hspan]; exact Submodule.mem_top
  have h1 := hmem B le_rfl
  simp [e] at h1

end OMA.Aux482500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482500.main) := by
  intro h
  exact OMA.Aux482500.notFin
    (h OMA.Aux482500.A OMA.Aux482500.R OMA.Aux482500.finM OMA.Aux482500.bij)
