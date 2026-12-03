import OMAStatements.S_mo_348858
import Mathlib

namespace OMA.W274

open MvPowerSeries

theorem pw {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (hp : p ≠ 0) (n : ℕ)
    (f : MvPowerSeries ℕ K) (d : ℕ →₀ ℕ) :
    coeff (p ^ n • d) (f ^ (p ^ n)) = (coeff d f) ^ (p ^ n) := by
  rw [← MvPowerSeries.map_iterateFrobenius_expand p hp f n, coeff_map, coeff_expand_smul,
    iterateFrobenius_def]

theorem pw0 {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (hp : p ≠ 0) (n : ℕ)
    (f : MvPowerSeries ℕ K) (m : ℕ →₀ ℕ) (h : coeff m (f ^ (p ^ n)) ≠ 0) :
    ∃ d : ℕ →₀ ℕ, m = p ^ n • d ∧ coeff d f ≠ 0 := by
  by_cases hdv : ∀ i, p ^ n ∣ m i
  · have e : m = p ^ n • (m.mapRange (fun a => a / p ^ n) (by simp)) := by
      ext i
      simp [Nat.mul_div_cancel' (hdv i)]
    refine ⟨m.mapRange (fun a => a / p ^ n) (by simp), e, ?_⟩
    intro h0
    apply h
    rw [e, pw p hp, h0]
    exact zero_pow (pow_ne_zero n hp)
  · push Not at hdv
    obtain ⟨i, hi⟩ := hdv
    exfalso
    apply h
    rw [← MvPowerSeries.map_iterateFrobenius_expand p hp f n, coeff_map,
      coeff_expand_of_not_dvd _ _ _ hi, map_zero]

/-- the generating set -/
def S (K : Type*) [Field K] (p : ℕ) : Set (MvPowerSeries ℕ K) :=
  {f | ∀ d : ℕ →₀ ℕ, (∀ i : ℕ, d i < p ^ (i + 1)) → f d = 0}

theorem span_vanish {K : Type*} [Field K] (p : ℕ) (f : MvPowerSeries ℕ K)
    (hf : f ∈ Ideal.span (S K p)) :
    ∀ d : ℕ →₀ ℕ, (∀ i : ℕ, d i < p ^ (i + 1)) → coeff d f = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact fun d hd => hx d hd
  | zero => intro d _; simp
  | add x y _ _ hx hy =>
    intro d hd
    rw [map_add, hx d hd, hy d hd, add_zero]
  | smul a x _ hx =>
    intro d hd
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro xy hxy
    have hle : xy.2 ≤ d := by
      have h' := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      rw [← h']; exact le_add_self
    rw [hx xy.2 (fun i => lt_of_le_of_lt (hle i) (hd i)), mul_zero]

theorem not_rad {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (hp : p ≠ 0)
    (h : MvPowerSeries ℕ K) (hh : h ∉ (Ideal.span (S K p)).radical) (j : ℕ) :
    ∃ d : ℕ →₀ ℕ, coeff d h ≠ 0 ∧ ∀ i, p ^ j * d i < p ^ (i + 1) := by
  by_contra hcon
  push Not at hcon
  apply hh
  refine ⟨p ^ j, Ideal.subset_span ?_⟩
  intro m hm
  by_contra hne
  obtain ⟨d, hd, hd0⟩ := pw0 p hp j h m hne
  obtain ⟨i, hi⟩ := hcon d hd0
  have := hm i
  rw [hd] at this
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  omega

theorem aux.{u} : ∀ (K : Type u) [Field K] (p : ℕ) [CharP K p], 2 < p →
    (Ideal.span {f : MvPowerSeries ℕ K |
      ∀ d : ℕ →₀ ℕ, (∀ i : ℕ, d i < p ^ (i + 1)) → f d = 0}).radical.IsPrime := by
  intro K _ p _ hp2
  have hp : p ≠ 0 := by omega
  have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp
  have : ExpChar K p := ExpChar.prime hprime
  have hp1 : 1 < p := by omega
  change (Ideal.span (S K p)).radical.IsPrime
  constructor
  · intro htop
    have h1 : (1 : MvPowerSeries ℕ K) ∈ (Ideal.span (S K p)).radical := by rw [htop]; trivial
    obtain ⟨n, hn⟩ := h1
    rw [one_pow] at hn
    have := span_vanish p 1 hn 0 (fun i => by simp; exact Nat.pos_of_ne_zero (pow_ne_zero _ hp))
    simp at this
  · intro f g hfg
    by_contra hcon
    push Not at hcon
    obtain ⟨hf, hg⟩ := hcon
    obtain ⟨n, hn⟩ := hfg
    -- Q = p ^ n
    have hQ : (f * g) ^ (p ^ n) ∈ Ideal.span (S K p) := by
      have hle : n ≤ p ^ n := le_of_lt (Nat.lt_pow_self hp1)
      have e : (f * g) ^ (p ^ n) = (f * g) ^ (p ^ n - n) * (f * g) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [e]
      exact Ideal.mul_mem_left _ _ hn
    obtain ⟨e0, he0, he0D⟩ := not_rad p hp g hg (n + 1)
    -- bound on e0
    have hB : ∀ i, e0 i < p ^ (e0.support.sup e0) := by
      intro i
      by_cases hi : i ∈ e0.support
      · exact lt_of_le_of_lt (Finset.le_sup hi) (Nat.lt_pow_self hp1)
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.pos_of_ne_zero (pow_ne_zero _ hp)
    set t := e0.support.sup e0 with ht
    obtain ⟨c, hc, hcD⟩ := not_rad p hp f hf (n + t + 1)
    obtain ⟨d0, hd0, hmin⟩ := WellFounded.has_min wellFounded_lt
      {d : ℕ →₀ ℕ | d ≤ c ∧ coeff d f ≠ 0} ⟨c, le_refl c, hc⟩
    have hd0c : d0 ≤ c := hd0.1
    have hd0f : coeff d0 f ≠ 0 := hd0.2
    have hmem : f ^ (p ^ (n + t)) * g ^ (p ^ n) ∈ Ideal.span (S K p) := by
      have hle : p ^ n ≤ p ^ (n + t) := Nat.pow_le_pow_right (by omega) (by omega)
      have e : f ^ (p ^ (n + t)) * g ^ (p ^ n) = f ^ (p ^ (n + t) - p ^ n) * (f * g) ^ (p ^ n) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [e]
      exact Ideal.mul_mem_left _ _ hQ
    have hmD : ∀ i, (p ^ (n + t) • d0 + p ^ n • e0) i < p ^ (i + 1) := by
      intro i
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have h1 := hcD i
      have h2 := he0D i
      have h3 : p ^ (n + t + 1) * d0 i ≤ p ^ (n + t + 1) * c i :=
        Nat.mul_le_mul_left _ (hd0c i)
      have h4 : p * (p ^ (n + t) * d0 i + p ^ n * e0 i) < p * p ^ (i + 1) := by
        have e1 : p * (p ^ (n + t) * d0 i + p ^ n * e0 i)
            = p ^ (n + t + 1) * d0 i + p ^ (n + 1) * e0 i := by ring
        rw [e1]
        have : 2 * p ^ (i + 1) ≤ p * p ^ (i + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      exact Nat.lt_of_mul_lt_mul_left h4
    have hzero := span_vanish p _ hmem _ hmD
    rw [coeff_mul, Finset.sum_eq_single (p ^ (n + t) • d0, p ^ n • e0)] at hzero
    · rw [pw p hp, pw p hp] at hzero
      exact mul_ne_zero (pow_ne_zero _ hd0f) (pow_ne_zero _ he0) hzero
    · rintro ⟨x, y⟩ hxy hne
      replace hxy := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      simp only at hxy ⊢
      by_contra hprod
      have hx : coeff x (f ^ (p ^ (n + t))) ≠ 0 := left_ne_zero_of_mul hprod
      have hy : coeff y (g ^ (p ^ n)) ≠ 0 := right_ne_zero_of_mul hprod
      obtain ⟨d, rfl, hdf⟩ := pw0 p hp _ f x hx
      obtain ⟨e, rfl, _⟩ := pw0 p hp _ g y hy
      have hcoord : ∀ i, p ^ (n + t) * d i + p ^ n * e i = p ^ (n + t) * d0 i + p ^ n * e0 i := by
        intro i
        have := DFunLike.congr_fun hxy i
        simpa using this
      have hpn : 0 < p ^ n := Nat.pos_of_ne_zero (pow_ne_zero _ hp)
      have hdle : d ≤ d0 := by
        intro i
        by_contra hlt
        have hlt' : d0 i + 1 ≤ d i := by omega
        have h1 : p ^ (n + t) * (d0 i + 1) ≤ p ^ (n + t) * d i := Nat.mul_le_mul_left _ hlt'
        have h2 : p ^ n * e0 i < p ^ n * p ^ t := Nat.mul_lt_mul_of_pos_left (hB i) hpn
        have h3 : p ^ (n + t) = p ^ n * p ^ t := pow_add p n t
        have h4 := hcoord i
        rw [Nat.mul_add, mul_one] at h1
        omega
      have hdd : d = d0 := by
        by_contra hdne
        exact hmin d ⟨le_trans hdle hd0c, hdf⟩ (lt_of_le_of_ne hdle hdne)
      subst hdd
      apply hne
      have hee : e = e0 := by
        ext i
        have h4 := hcoord i
        have : p ^ n * e i = p ^ n * e0 i := by omega
        exact Nat.eq_of_mul_eq_mul_left hpn this
      rw [hee]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]

end OMA.W274

theorem OMA.solution : type_of% @OMA.S_mo_348858.main := OMA.W274.aux
