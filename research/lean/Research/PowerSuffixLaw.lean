import Mathlib

/-!
# Decimal suffixes of powers of three in translated intervals

At precision k+4 the powers of three have period 500·10^k. In each complete
period, the low four digits range over the same 500 endings as at precision
four, and every possible choice of the upper k digits occurs once above each
ending. The starting exponent is arbitrary.
-/

namespace PowerSuffix

def width (k : ℕ) := 10000 * 10^k
def period (k : ℕ) := 500 * 10^k

private theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity
private theorem period_pos (k : ℕ) : 0 < period k := by unfold period; positivity

private theorem width_succ (k : ℕ) : width (k+1) = width k * 10 := by simp [width, pow_succ, Nat.mul_assoc]
private theorem period_succ (k : ℕ) : period (k+1) = period k * 10 := by simp [period, pow_succ, Nat.mul_assoc]

private theorem linear (x n : ℕ) : ∃ z : ℕ, (1+x)^n = 1+n*x+x^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨n+z+z*x, by rw [pow_succ,hz]; ring⟩

private theorem lift (k : ℕ) :
    ∃ c : ℕ, 3^(period k) = 1 + width k*c ∧ c % 10 = 1 := by
  induction k with
  | zero => exact ⟨3^500/10000, by decide +kernel, by decide +kernel⟩
  | succ k ih =>
    obtain ⟨c,hc,hu⟩ := ih
    obtain ⟨z,hz⟩ := linear (width k*c) 10
    use c + 1000 * 10^k*c^2*z
    constructor
    · rw [period_succ, pow_mul, hc, hz, width_succ]
      unfold width
      ring
    · simpa [Nat.add_mod, Nat.mul_mod] using hu

private theorem returning (k d : ℕ) (h : 3^d ≡ 1 [MOD width k]) : period k ∣ d := by
  induction k generalizing d with
  | zero =>
    have base : 3^500 ≡ 1 [MOD 10000] := by decide +kernel
    have hperiod : 3^d ≡ 3^(d%500) [MOD 10000] := by
      have he : d = d%500 + 500*(d/500) := (Nat.mod_add_div _ _).symm
      conv_lhs => rw [he, pow_add, pow_mul]
      simpa only [one_pow, Nat.mul_one] using (base.pow (d/500)).mul_left (3^(d%500))
    have chk : ∀ r : Fin 500, 3^r.val % 10000 = 1 → r.val = 0 := by decide +kernel
    apply Nat.dvd_of_mod_eq_zero
    exact chk ⟨d%500,Nat.mod_lt _ (by decide)⟩ (hperiod.symm.trans h)
  | succ k ih =>
    rw [width_succ] at h
    obtain ⟨q,rfl⟩ := ih d (h.of_mul_right 10)
    rw [period_succ]
    apply Nat.mul_dvd_mul_left
    obtain ⟨c,hc,hu⟩ := lift k
    obtain ⟨z,hz⟩ := linear (width k*c) q
    rw [pow_mul,hc,hz] at h
    have he : 1 + q * (width k * c) + (width k*c)^2*z =
      1 + width k * (q*c + width k*c^2*z) := by ring
    rw [he, Nat.add_modEq_left_iff] at h
    have hcancel : 10 ∣ q*c + width k*c^2*z := Nat.dvd_of_mul_dvd_mul_left (width_pos k) h
    have hdiv : 10 ∣ width k*c^2*z := by unfold width; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    have hprod := (Nat.dvd_add_iff_left hdiv).mpr hcancel
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.mul_mod, hu] using Nat.mod_eq_zero_of_dvd hprod

theorem exact_period (k d : ℕ) : 3^d ≡ 1 [MOD width k] ↔ period k ∣ d := by
  refine ⟨returning k d, ?_⟩
  rintro ⟨q,rfl⟩
  obtain ⟨c,hc,_⟩ := lift k
  have hbase : 3^(period k) ≡ 1 [MOD width k] := by rw [hc]; simp
  simpa [pow_mul] using hbase.pow q

private theorem coprime_width (k n : ℕ) : (3^n).Coprime (width k) := by
  exact ((show Nat.Coprime 3 10000 by decide).mul_right ((show Nat.Coprime 3 10 by decide).pow_right k)).pow_left n

theorem translate_inj {k start i j : ℕ} (hi : i < period k) (hj : j < period k)
    (he : 3^(start+i) % width k = 3^(start+j) % width k) : i=j := by
  wlog hle : i ≤ j generalizing i j with H
  · exact (H hj hi he.symm (by omega)).symm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  change 3^(start+i) ≡ 3^(start+(i+d)) [MOD width k] at he
  rw [←Nat.add_assoc, pow_add 3 (start+i)] at he
  have he' : 3^(start+i)*1 ≡ 3^(start+i)*3^d [MOD width k] := by simpa using he
  have hd := (exact_period k d).mp ((Nat.ModEq.cancel_left_of_coprime (coprime_width k (start+i)).symm he').symm)
  have : d = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

end PowerSuffix


namespace PowerSuffix
open Finset

/-- The 500 admissible four-digit endings of powers of three. -/
def endings := (range 500).image fun n : ℕ => 3^n % 10000

/-- At arbitrary precision, only the final four places restrict which residues occur. -/
def residues (k : ℕ) :=
  (endings ×ˢ range (10^k)).image fun p : ℕ × ℕ => p.1 + 10000*p.2

private theorem ending_lt {x : ℕ} (hx : x ∈ endings) : x < 10000 := by
  obtain ⟨n, _, rfl⟩ := mem_image.mp hx
  exact Nat.mod_lt _ (by decide)

private theorem orbit_mem (n : ℕ) : 3^n % 10000 ∈ endings := by
  let r := n%500
  refine mem_image.mpr ⟨r, mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  have he : n = r+500*(n/500) := (Nat.mod_add_div _ _).symm
  have hb : 3^500 ≡ 1 [MOD 10000] := by decide +kernel
  change 3^r ≡ 3^n [MOD 10000]
  conv_rhs => rw [he, pow_add, pow_mul]
  symm
  simpa only [one_pow,Nat.mul_one] using (hb.pow (n/500)).mul_left (3^r)

attribute [local irreducible] endings residues

private theorem code_inj (k : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1+10000*p.2) (↑(endings ×ˢ range (10^k))) := by
  rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ he
  have ha := ending_lt (mem_product.mp h₁).1
  have hc := ending_lt (mem_product.mp h₂).1
  change a+10000*b = c+10000*d at he
  apply Prod.ext <;> dsimp at * <;> omega

theorem residues_card (k : ℕ) : (residues k).card = period k := by
  have he : endings.card = 500 := by
    rw [endings, card_image_of_injOn, card_range]
    intro i hi j hj h
    apply translate_inj (k := 0) (start := 0) (by simpa [period] using mem_range.mp hi)
      (by simpa [period] using mem_range.mp hj)
    simpa [width] using h
  rw [residues,card_image_of_injOn (code_inj k),card_product,he,card_range,period]

def suffix (k n : ℕ) := 3^n % width k

theorem residues_iff (k x : ℕ) :
    x ∈ residues k ↔ x < width k ∧ x%10000 ∈ endings := by
  constructor
  · intro hx
    rw [residues] at hx
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp h
    have hu' := ending_lt hu
    have hv' := mem_range.mp hv
    change u+10000*v < 10000*10^k ∧ (u+10000*v)%10000 ∈ endings
    refine ⟨by omega, ?_⟩
    simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu'] using hu
  · rintro ⟨hx,hr⟩
    rw [residues]
    refine mem_image.mpr ⟨(x%10000,x/10000),mem_product.mpr ⟨hr,mem_range.mpr ?_⟩,Nat.mod_add_div _ _⟩
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [width,Nat.mul_comm] using hx)

theorem suffix_mem (k n : ℕ) : suffix k n ∈ residues k := by
  apply (residues_iff k _).mpr
  refine ⟨Nat.mod_lt _ (by unfold width; positivity), ?_⟩
  unfold suffix
  rw [Nat.mod_mod_of_dvd _ (show 10000 ∣ width k from ⟨_,rfl⟩)]
  exact orbit_mem n

theorem translated_orbit (k b : ℕ) :
    ((range (period k)).image fun i => suffix k (b+i)) = residues k := by
  apply eq_of_subset_of_card_le
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact suffix_mem k (b+i)
  · rw [residues_card,card_image_of_injOn,card_range]
    exact fun i hi j hj he => translate_inj (mem_range.mp hi) (mem_range.mp hj) he

theorem period_count (k start : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (period k)).filter fun i => P (suffix k (start+i))).card =
    ((residues k).filter P).card := by
  rw [← translated_orbit k start,filter_image,card_image_of_injOn]
  exact fun i hi j hj he => translate_inj (mem_range.mp (mem_filter.mp hi).1)
    (mem_range.mp (mem_filter.mp hj).1) he

/-- Each admissible suffix occurs twenty times in every translated block of width 10^(k+4). -/
theorem uniform_count (k start : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (width k)).filter fun i => P (suffix k (start+i))).card =
    20 * ((residues k).filter P).card := by
  have counts (j : ℕ) : ((range (period k*j)).filter fun i => P (suffix k (start+i))).card =
      j * ((residues k).filter P).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, card_filter, sum_range_add]
      have h1 := period_count k (start+period k*j) P
      simp only [Nat.add_assoc] at h1
      simp only [← card_filter]
      rw [ih,h1,Nat.succ_mul]
  have hw : width k = period k*20 := by unfold width period; ring
  simpa only [hw] using counts 20

end PowerSuffix

#print axioms PowerSuffix.exact_period
#print axioms PowerSuffix.translated_orbit
#print axioms PowerSuffix.uniform_count
