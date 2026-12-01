import OMAStatements.S_mo_428775

-- Problem: mo-428775
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_428775.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO428775

open Polynomial OMA.S_mo_428775 UniqueFactorizationMonoid

variable {F : Type} [Field F]

private def Admissible (k : ℕ) (p : F[X]) (ab : F[X] × F[X]) : Prop :=
  ab.1.Monic ∧ ab.2.Monic ∧ KFree k ab.2 ∧ ab.1 ^ k * ab.2 = p

private theorem factor_exists {k : ℕ} (hk : 2 ≤ k) (p : F[X]) (hp : p.Monic) :
    ∃ ab, Admissible k p ab := by
  classical
  suffices H : ∀ n : ℕ, ∀ q : F[X], q.natDegree = n → q.Monic → ∃ ab, Admissible k q ab from
    H _ p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hdeg hq
    by_cases hf : KFree k q
    · exact ⟨(1, q), monic_one, hq, hf, by simp⟩
    unfold KFree at hf
    push Not at hf
    obtain ⟨r, hr, hdiv⟩ := hf
    let s := normalize r
    have hs : s.Monic := monic_normalize hr.ne_zero
    have hsi : Irreducible s := (associated_normalize r).irreducible hr
    have hsq : s ^ k ∣ q := (pow_dvd_pow_of_dvd (normalize_associated r).dvd k).trans hdiv
    obtain ⟨t, hqt⟩ := hsq
    have ht : t.Monic := Monic.of_mul_monic_left (hs.pow k) (hqt ▸ hq)
    have hlt : t.natDegree < n := by
      rw [← hdeg, hqt, natDegree_mul (pow_ne_zero _ hs.ne_zero) ht.ne_zero, natDegree_pow]
      have hpos : 0 < k * s.natDegree := Nat.mul_pos (by omega) hsi.natDegree_pos
      omega
    obtain ⟨⟨a, b⟩, ha, hb, hfb, he⟩ := ih _ hlt t rfl ht
    refine ⟨(s * a, b), hs.mul ha, hb, hfb, ?_⟩
    change (s * a) ^ k * b = q
    change a ^ k * b = t at he
    rw [mul_pow, mul_assoc, he, ← hqt]

private theorem quotient_digit_unique {k x y u v : ℕ}
    (h : k*x + y = k*u + v) (hy : y < k) (hv : v < k) : x = u := by
  rcases lt_trichotomy x u with hlt | he | hgt
  · have hs := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hs
    omega
  · exact he
  · have hs := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ] at hs
    omega

theorem factor_existsUnique {k : ℕ} (hk : 2 ≤ k) (p : F[X]) (hp : p.Monic) :
    ∃! ab : F[X] × F[X],
      ab.1.Monic ∧ ab.2.Monic ∧ KFree k ab.2 ∧ ab.1 ^ k * ab.2 = p := by
  classical
  have bound {b : F[X]} (hb : b.Monic) (hf : KFree k b) (r : F[X]) :
      (normalizedFactors b).count r < k := by
    by_contra! hle
    have hmem : r ∈ normalizedFactors b := Multiset.count_pos.mp (by omega)
    obtain ⟨hir, hmr, _⟩ := (Polynomial.mem_normalizedFactors_iff hb.ne_zero).mp hmem
    apply hf r hir
    apply (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hir.ne_zero) hb.ne_zero).mpr
    rw [hir.normalizedFactors_pow, hmr.normalize_eq_self]
    exact Multiset.le_count_iff_replicate_le.mp hle
  obtain ⟨⟨a, b⟩, ha, hb, hfb, e⟩ := factor_exists hk p hp
  refine ⟨(a, b), ⟨ha, hb, hfb, e⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hc, hd, hfd, e'⟩
  have eq : c ^ k * d = a ^ k * b := e'.trans e.symm
  have multis := congrArg (fun z : F[X] => normalizedFactors z) eq
  change normalizedFactors (c ^ k * d) = normalizedFactors (a ^ k * b) at multis
  rw [normalizedFactors_mul (pow_ne_zero _ hc.ne_zero) hd.ne_zero,
    normalizedFactors_mul (pow_ne_zero _ ha.ne_zero) hb.ne_zero,
    normalizedFactors_pow, normalizedFactors_pow] at multis
  have hca : c = a := by
    apply eq_of_monic_of_associated hc ha
    apply (associated_iff_normalizedFactors_eq_normalizedFactors hc.ne_zero ha.ne_zero).mpr
    apply Multiset.ext'
    intro r
    have he := congrArg (Multiset.count r) multis
    simp only [Multiset.count_add, Multiset.count_nsmul] at he
    exact quotient_digit_unique he (bound hd hfd r) (bound hb hfb r)
  subst c
  exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero _ ha.ne_zero) eq)

end MO428775

namespace MO428775

open Polynomial
open OMA.S_mo_428775

abbrev Monics (F : Type) [Field F] (n : ℕ) :=
  {p : F[X] // p.Monic ∧ p.natDegree = n}

abbrev FreeMonics (F : Type) [Field F] (k n : ℕ) :=
  {p : F[X] // p.Monic ∧ p.natDegree = n ∧ KFree k p}

private noncomputable def coeffEquiv (F : Type) [Field F] (n : ℕ) :
    Monics F n ≃ (Fin n → F) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv

private theorem card_monics (F : Type) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (Monics F n) = Fintype.card F ^ n := by
  rw [Nat.card_congr (coeffEquiv F n), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

private instance (F : Type) [Field F] [Fintype F] (n : ℕ) :
    Finite (Monics F n) :=
  Finite.of_injective _ (coeffEquiv F n).injective

private instance (F : Type) [Field F] [Fintype F] (k n : ℕ) :
    Finite (FreeMonics F k n) :=
  Finite.of_injective (fun p => (⟨p.val, p.property.1, p.property.2.1⟩ : Monics F n))
    (fun _ _ h => Subtype.ext (congrArg (fun p : Monics F n => p.val) h))

private abbrev Pieces (F : Type) [Field F] (k n : ℕ) :=
  (j : Fin (n / k + 1)) × (Monics F j × FreeMonics F k (n-k*j))

private noncomputable def assemble {F : Type} [Field F] {k n : ℕ} (hk : 0 < k)
    (x : Pieces F k n) : Monics F n := by
  rcases x with ⟨j, a, b⟩
  have hj : k * (j : ℕ) ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hk).mp (Nat.le_of_lt_succ j.isLt)
  refine ⟨a.val ^ k * b.val, (a.property.1.pow k).mul b.property.1, ?_⟩
  rw [natDegree_mul (a.property.1.pow k).ne_zero b.property.1.ne_zero,
    a.property.1.natDegree_pow, a.property.2, b.property.2.1, Nat.add_sub_of_le hj]

private theorem convolution {F : Type} [Field F] [Fintype F] {k : ℕ} (hk : 0 < k)
    (uniqueFactors : ∀ (p : F[X]), p.Monic → ∃! ab : F[X] × F[X],
      ab.1.Monic ∧ ab.2.Monic ∧ KFree k ab.2 ∧ ab.1 ^ k * ab.2 = p) (n : ℕ) :
    Fintype.card F ^ n =
      ∑ j ∈ Finset.range (n/k+1), Fintype.card F ^ j * Nat.card (FreeMonics F k (n-k*j)) := by
  classical
  have bij : Function.Bijective (assemble (F := F) (n := n) hk) := by
    constructor
    · rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
      have he : a.val ^ k * b.val = c.val ^ k * d.val := congrArg Subtype.val h
      have hab := uniqueFactors (c.val ^ k * d.val) ((c.property.1.pow k).mul d.property.1)
      have ee : (a.val, b.val) = (c.val, d.val) :=
        hab.unique ⟨a.property.1, b.property.1, b.property.2.2, he⟩
          ⟨c.property.1, d.property.1, d.property.2.2, rfl⟩
      have ea := congrArg Prod.fst ee
      have eb := congrArg Prod.snd ee
      have hij : i = j := Fin.ext (a.property.2.symm.trans ((congrArg natDegree ea).trans c.property.2))
      subst j
      have hac : a = c := Subtype.ext ea
      have hbd : b = d := Subtype.ext eb
      subst c
      subst d
      rfl
    · intro p
      obtain ⟨⟨a,b⟩, ⟨ha,hb,hf,he⟩, _⟩ := uniqueFactors p.val p.property.1
      have hd : k * a.natDegree + b.natDegree = n := by
        rw [← ha.natDegree_pow, ← natDegree_mul (ha.pow k).ne_zero hb.ne_zero, he, p.property.2]
      have hle : a.natDegree ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by
        rw [Nat.mul_comm]
        omega)
      let j : Fin (n/k+1) := ⟨a.natDegree, Nat.lt_succ_of_le hle⟩
      refine ⟨⟨j, ⟨a, ha, rfl⟩, ⟨b, hb, ?_, hf⟩⟩, Subtype.ext he⟩
      change b.natDegree = n - k * a.natDegree
      omega
  calc
    _ = Nat.card (Monics F n) := (card_monics F n).symm
    _ = Nat.card (Pieces F k n) := Nat.card_congr (Equiv.ofBijective _ bij).symm
    _ = ∑ j : Fin (n/k+1), Fintype.card F ^ (j : ℕ) *
        Nat.card (FreeMonics F k (n-k*j)) := by
      rw [Nat.card_sigma]
      simp only [Nat.card_prod, card_monics]
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun j : ℕ => Fintype.card F ^ j * Nat.card (FreeMonics F k (n-k*j))) (n/k+1)

private theorem extract_count (q k : ℕ) (hk : 0 < k) (N : ℕ → ℕ)
    (conv : ∀ n, q^n = ∑ j ∈ Finset.range (n/k+1), q^j * N (n-k*j)) (n : ℕ) :
    N n = if n < k then q^n else q^n - q^(n-k+1) := by
  split_ifs with h
  · simpa [Nat.div_eq_of_lt h] using (conv n).symm
  · let m := n-k
    have hn : n = m+k := by dsimp [m]; omega
    have hdiv : n/k = m/k+1 := by rw [hn, Nat.add_div_right _ hk]
    have hsum := conv n
    rw [hdiv, Finset.sum_range_succ'] at hsum
    have shift (j : ℕ) : n - k*(j+1) = m-k*j := by rw [Nat.mul_succ, hn]; omega
    simp only [shift, pow_zero, Nat.mul_zero, Nat.sub_zero, one_mul, pow_succ',
      Nat.mul_assoc, ← Finset.mul_sum] at hsum
    rw [← conv m] at hsum
    change N n = q ^ n - q ^ (m+1)
    rw [pow_succ']
    omega

end MO428775

theorem OMA.solution : type_of% @OMA.S_mo_428775.main := by
  intro F _ _ k n hk
  have hkpos : 0 < k := by omega
  exact MO428775.extract_count (Fintype.card F) k hkpos
    (fun t => Nat.card (MO428775.FreeMonics F k t))
    (MO428775.convolution hkpos (MO428775.factor_existsUnique hk)) n
