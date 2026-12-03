import OMAStatements.S_mo_208877
import Mathlib.RingTheory.RootsOfUnity.Complex

/- Independent finite-kernel Parseval/averaging bridge for the exact all-n target.
   Supplied formal statement: @yhay81, PR #132945. General ingredients: Mathlib. -/

open Complex
namespace D8DFT
noncomputable def omega (n : ℕ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I / n)
noncomputable def transform (n : ℕ) (x : Fin n → ℂ) (s : Fin n) : ℂ :=
  ∑ t : Fin n, omega n ^ ((s:ℕ)*(t:ℕ)) * x t

theorem primitive (n : ℕ) (hn : 0<n) : IsPrimitiveRoot (omega n) n := by
  have he : omega n = (Complex.exp (2*Real.pi*Complex.I/n))⁻¹ := by
    rw [omega, ← Complex.exp_neg]
    congr 1
    ring
  rw [he]
  exact (Complex.isPrimitiveRoot_exp n hn.ne').inv

theorem orthogonal (n : ℕ) (hn : 0<n) (t u : Fin n) :
    (∑ s : Fin n, omega n ^ ((t:ℕ)*(s:ℕ)) *
      (starRingEnd ℂ) (omega n ^ ((u:ℕ)*(s:ℕ)))) = if t=u then (n:ℂ) else 0 := by
  let z := omega n
  have hp : IsPrimitiveRoot z n := primitive n hn
  have hz : ‖z‖=1 := hp.norm'_eq_one hn.ne'
  have hzn : z^n=1 := hp.pow_eq_one
  have hnorm (k : ℕ) : ‖z^k‖=1 := by rw [norm_pow,hz,one_pow]
  have hre : ∀ s : Fin n,
      z^((t:ℕ)*(s:ℕ)) * (starRingEnd ℂ) (z^((u:ℕ)*(s:ℕ))) =
        (z^(t:ℕ) * (starRingEnd ℂ) (z^(u:ℕ)))^(s:ℕ) := by
    intro s
    simp only [mul_pow,← pow_mul,map_pow]
  change (∑ s : Fin n, z^((t:ℕ)*(s:ℕ)) *
    (starRingEnd ℂ) (z^((u:ℕ)*(s:ℕ)))) = _
  simp_rw [hre]
  by_cases htu : t=u
  · subst u
    have hb : z^(t:ℕ)*(starRingEnd ℂ) (z^(t:ℕ))=1 := by
      rw [Complex.mul_conj',hnorm]
      norm_num
    simp only [hb, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, if_pos rfl, ite_true]
  · rw [if_neg htu]
    let b := z^(t:ℕ)*(starRingEnd ℂ) (z^(u:ℕ))
    have hbpow : b^n=1 := by
      dsimp [b]
      rw [mul_pow,←map_pow,←pow_mul,←pow_mul]
      rw [Nat.mul_comm (t:ℕ) n,Nat.mul_comm (u:ℕ) n,pow_mul,pow_mul,hzn]
      simp
    have hbne : b≠1 := by
      intro hb
      change z^(t:ℕ)*(starRingEnd ℂ) (z^(u:ℕ))=1 at hb
      rw [←Complex.inv_eq_conj (hnorm (u:ℕ))] at hb
      have hb0 : z^(u:ℕ)≠0 := by
        intro he
        have hh := hnorm (u:ℕ)
        simp [he] at hh
      have he := congrArg (fun w : ℂ => w*z^(u:ℕ)) hb
      simp only [mul_assoc,inv_mul_cancel₀ hb0,mul_one,one_mul] at he
      exact htu (Fin.ext (hp.pow_inj t.isLt u.isLt he))
    change (∑ s : Fin n, b^(s:ℕ))=0
    rw [Fin.sum_univ_eq_sum_range]
    have hgeom := geom_sum_mul b n
    rw [hbpow,sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hbne)

theorem parseval {n : ℕ} (K : Fin n → Fin n → ℂ)
    (hK : ∀ t u, (∑ s, K s t * (starRingEnd ℂ) (K s u)) = if t=u then (n:ℂ) else 0)
    (x : Fin n → ℂ) :
    (∑ s : Fin n, ‖∑ t, K s t*x t‖^2) = (n:ℝ)*(∑ t : Fin n, ‖x t‖^2) := by
  have hh : (∑ s : Fin n, (∑ t, K s t*x t) * (starRingEnd ℂ) (∑ t, K s t*x t)) =
      (n:ℂ)*(∑ t : Fin n, x t*(starRingEnd ℂ) (x t)) := by
    calc
      _ = ∑ s : Fin n, ∑ t : Fin n, ∑ u : Fin n,
          (K s t * (starRingEnd ℂ) (K s u)) * (x t*(starRingEnd ℂ) (x u)) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [map_mul]
        ring
      _ = ∑ t : Fin n, ∑ u : Fin n,
          (∑ s : Fin n, K s t * (starRingEnd ℂ) (K s u)) * (x t*(starRingEnd ℂ) (x u)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_mul]
      _ = _ := by simp [hK,Finset.mul_sum]
  have hh' : (∑ s : Fin n, ((‖∑ t, K s t*x t‖^2 : ℝ) : ℂ)) =
      (n:ℂ)*(∑ t : Fin n, ((‖x t‖^2 : ℝ) : ℂ)) := by
    simpa only [Complex.mul_conj', Complex.ofReal_pow] using hh
  exact_mod_cast hh'


theorem max_bound {n : ℕ} (hn : 0<n) (K : Fin n → Fin n → ℂ)
    (hK : ∀ t u, (∑ s, K s t * (starRingEnd ℂ) (K s u)) = if t=u then (n:ℂ) else 0)
    (x : Fin n → ℂ) :
    ∃ s : Fin n, Real.sqrt (∑ t : Fin n, ‖x t‖^2) ≤ ‖∑ t, K s t*x t‖ := by
  let E : ℝ := ∑ t : Fin n, ‖x t‖^2
  have he : 0≤E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp := parseval K hK x
  have hx : ∃ s : Fin n, E ≤ ‖∑ t, K s t*x t‖^2 := by
    by_contra h
    push_neg at h
    have hlt := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun s => ‖∑ t, K s t*x t‖^2) (g := fun _ => E)
      (fun s _ => (h s).le)
      ⟨⟨0,hn⟩,Finset.mem_univ _,h _⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlt
    change (∑ s : Fin n, ‖∑ t, K s t*x t‖^2) = (n:ℝ)*E at hp
    linarith
  obtain ⟨s,hs⟩ := hx
  exact ⟨s,Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hs⟩⟩

theorem full_target : ∀ n : ℕ, 0<n →
      (∀ t t' : Fin n, ∑ s : Fin n, omega n ^ ((t:ℕ)*(s:ℕ)) *
        (starRingEnd ℂ) (omega n ^ ((t':ℕ)*(s:ℕ))) = if t=t' then (n:ℂ) else 0) ∧
      (∀ x : Fin n → ℂ, ∃ s : Fin n,
        Real.sqrt (∑ t, ‖x t‖^2) ≤ ‖transform n x s‖) ∧
      (∀ x : Fin n → ℂ, (∀ t, x t=1 ∨ x t = -1) →
        ∃ s : Fin n, Real.sqrt n ≤ ‖transform n x s‖) := by
  intro n hn
  have hK : ∀ t u : Fin n,
      (∑ s : Fin n, omega n^((s:ℕ)*(t:ℕ))*(starRingEnd ℂ) (omega n^((s:ℕ)*(u:ℕ)))) =
        if t=u then (n:ℂ) else 0 := by
    intro t u
    simpa only [Nat.mul_comm] using orthogonal n hn t u
  refine ⟨orthogonal n hn,fun x => max_bound hn _ hK x,?_⟩
  intro x hx
  have hnorm : ∀ t : Fin n, ‖x t‖^2 = 1 := by
    intro t
    rcases hx t with h|h <;> rw [h] <;> norm_num
  obtain ⟨s,hs⟩ := max_bound hn _ hK x
  refine ⟨s,?_⟩
  simpa only [transform,hnorm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using hs

end D8DFT

theorem OMA.solution : type_of% @OMA.S_mo_208877.main :=
  D8DFT.full_target
