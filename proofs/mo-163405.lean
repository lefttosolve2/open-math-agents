import OMAStatements.S_mo_163405
import Mathlib

/-!
# A uniform lower estimate with a visible sieve cutoff

The Brun-Hooley blocks are adapted from @LordMike (PR #7395). The
new input is an arbitrary family of forbidden sets, one per modulus.
A linear form has at most one root per sieving prime. Pad their union
to exactly k residues before applying the lower bound. This avoids
any dependence on the sizes or coincidences of the shifts in the sieve.
For the logarithmic estimate we use the elementary Mertens second
theorem of @MBimrose, via the BalancedPrimes development.

A repeated prime in two forms divides a nonzero bounded determinant.
For prime squares above the cutoff we count progressions with an
explicit endpoint error. These are uniform finite estimates.
-/

/-!
Adapted from @LordMike, Erdos675.erdos_675.variants.brun.R1.H1, PR #7395.
Here each modulus has its own list of excluded residues. We use a lower-bound sieve of Brun-Hooley
type for pairwise coprime moduli, with Chebyshev-type sparsity from lcm(1..n) in place of
Mertens estimates. Sources: P. Erdos, Some unconventional problems in number theory,
Math. Mag. 52 (1979), item 5; C. Hooley, On an almost-pure sieve, Acta Arith. 66 (1994),
359-368; K. Ford and H. Halberstam, The Brun-Hooley sieve, J. Number Theory 81 (2000), 335-350.
-/
-- Credit: @LordMike

namespace UniformBrun

open Finset
abbrev Exclusions := ℕ → Finset ℕ
def Hit (b : ℕ) (_a : ℕ) (M : Exclusions) (k : ℕ) := k%b ∈ M b
instance decHit (b a : ℕ) (M : Exclusions) (k : ℕ) : Decidable (Hit b a M k) :=
  inferInstanceAs (Decidable (k%b ∈ M b))


/- ## Definitions (fixed) -/


def Adm (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ (W : Set ℕ).Pairwise Nat.Coprime ∧ ∀ b ∈ W, N < b ∧ ((range b).filter (fun r => ∃ a ∈ A, Hit b a M r)).card = A.card


noncomputable def ind (A : Finset ℕ) (M : Exclusions) (S : Finset ℕ) (k : ℕ) : ℝ :=
  if ∀ b ∈ S, ∃ a ∈ A, Hit b a M k then 1 else 0

/-- Weight of a block `P`; the coefficient of `S ⊆ P` is `c S.card`. -/
noncomputable def phi (A : Finset ℕ) (M : Exclusions) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ind A M S k

/-- Density of a block weight. -/
noncomputable def dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))

/-- Mass of a block weight (bounds the remainder). -/
noncomputable def mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, |c S.card| * g ^ S.card


def nu (A : Finset ℕ) (M : Exclusions) (P : Finset ℕ) (k : ℕ) : ℕ :=
  (P.filter (fun b => ∃ a ∈ A, Hit b a M k)).card

/-- Coefficients of the inclusion-exclusion sum truncated at order `m`. -/
noncomputable def cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0

/-- Coefficients of the first omitted term of order `m + 1`. -/
noncomputable def cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0

/-- Elementary symmetric sum of degree `i` of the numbers `t b`, `b ∈ P`. -/
noncomputable def esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b

/-- Lower end (exclusive) of block `j`. -/
def lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j

/-- Upper end (inclusive) of block `j`. -/
def hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)

/-- Block `j` of the moduli: those in `(lo j, hi j]`. -/
def blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)

/-- Truncation order of block `j` when there are `n` blocks. Always even. -/
def mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))


def sift (A : Finset ℕ) (M : Exclusions) (W : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter (fun k => ∀ b ∈ W, ∀ a ∈ A, ¬ Hit b a M k)

/- ## Block C: counting solutions by the Chinese remainder theorem -/

theorem adm_card_lt (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W) :
    ∀ b ∈ W, A.card < b := by
  intro b hb
  have h1 : A.card ≤ N := by
    have := Finset.card_le_card hadm.1
    simpa using this
  have h2 := (hadm.2.2 b hb).1
  omega

theorem adm_mono (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W S : Finset ℕ) (hadm : Adm A N M W) (hS : S ⊆ W) :
    Adm A N M S :=
  ⟨hadm.1, Set.Pairwise.mono (Finset.coe_subset.mpr hS) hadm.2.1, fun b hb => hadm.2.2 b (hS hb)⟩

theorem hit_mod (b a : ℕ) (M : Exclusions) (k : ℕ) : Hit b a M (k % b) ↔ Hit b a M k := by
  simp [Hit]
theorem hit_mod_of_dvd (b d a : ℕ) (M : Exclusions) (k : ℕ) (hbd : b ∣ d) :
    Hit b a M (k % d) ↔ Hit b a M k := by
  simp only [Hit,Nat.mod_mod_of_dvd _ hbd]

theorem crt_card (m n : ℕ) (h : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((range (m * n)).filter (fun k => P (k % m) ∧ Q (k % n))).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun k _ => (k % m, k % n))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ hm, hk.2.1⟩, Nat.mod_lt _ hn, hk.2.2⟩
  · intro k hk k' hk' heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
    simp only [Prod.mk.injEq] at heq
    have h1 : k ≡ k' [MOD m] := heq.1
    have h2 : k ≡ k' [MOD n] := heq.2
    have h3 : k ≡ k' [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt hk'.1] at h3
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hrs
    obtain ⟨⟨hrm, hPr⟩, hsn, hQs⟩ := hrs
    have hex : ∃ c, c < m * n ∧ c % m = r ∧ c % n = s := by
      refine ⟨(Nat.chineseRemainder h r s).1, Nat.chineseRemainder_lt_mul h r s hm.ne' hn.ne', ?_, ?_⟩
      · have := (Nat.chineseRemainder h r s).2.1
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hrm)
      · have := (Nat.chineseRemainder h r s).2.2
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hsn)
    obtain ⟨c, hlt, hcm, hcn⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by rw [hcm, hcn]; exact ⟨hPr, hQs⟩⟩,
      by simp [hcm, hcn]⟩

theorem period_card (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W)
    (S : Finset ℕ) (hS : S ⊆ W) :
    ((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, Hit b a M k)).card =
      A.card ^ S.card := by
  revert hS
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert b S hbS ih =>
    intro hS
    have hbW : b ∈ W := hS (Finset.mem_insert_self b S)
    have hSW : S ⊆ W := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ih' := ih hSW
    have hbN := (hadm.2.2 b hbW).1
    have hc := (hadm.2.2 b hbW).2
    have hbpos : 0 < b := by omega
    have hSpos : 0 < ∏ x ∈ S, x := Finset.prod_pos (fun x hx => by
      have := (hadm.2.2 x (hSW hx)).1
      omega)
    have hcop : Nat.Coprime b (∏ x ∈ S, x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      apply hadm.2.1 (Finset.mem_coe.mpr hbW) (Finset.mem_coe.mpr (hSW hx))
      rintro rfl
      exact hbS hx
    have hfilt : (range (b * ∏ x ∈ S, x)).filter (fun k => ∀ y ∈ insert b S, ∃ a ∈ A, Hit y a M k) =
        (range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, Hit b a M (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, Hit y a M (k % ∏ x ∈ S, x))) := by
      apply Finset.filter_congr
      intro k _
      have hb' : (∃ a ∈ A, Hit b a M k) ↔ (∃ a ∈ A, Hit b a M (k % b)) := by
        simp only [hit_mod]
      have hS' : (∀ y ∈ S, ∃ a ∈ A, Hit y a M k) ↔
          (∀ y ∈ S, ∃ a ∈ A, Hit y a M (k % ∏ x ∈ S, x)) := by
        constructor
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd y _ a M k hdv).mpr hd⟩
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd y _ a M k hdv).mp hd⟩
      simp only [Finset.forall_mem_insert]
      exact and_congr hb' hS'
    have hcrt : ((range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, Hit b a M (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, Hit y a M (k % ∏ x ∈ S, x)))).card =
        ((range b).filter (fun r => ∃ a ∈ A, Hit b a M r)).card *
          ((range (∏ x ∈ S, x)).filter (fun r => ∀ y ∈ S, ∃ a ∈ A, Hit y a M r)).card :=
      crt_card b (∏ x ∈ S, x) hcop hbpos hSpos (fun r => ∃ a ∈ A, Hit b a M r)
        (fun r => ∀ y ∈ S, ∃ a ∈ A, Hit y a M r)
    rw [Finset.prod_insert hbS, Finset.card_insert_of_notMem hbS, pow_succ', hfilt, hcrt,
      hc, ih']

theorem periodic_count_mul_aux1 (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s : ℕ) :
    ((Ico s (s + d)).filter P).card = ((range d).filter P).card := by
  have hP : Function.Periodic P d := fun k => propext (hper k)
  rw [Nat.filter_Ico_card_eq_of_periodic s d P hP, Nat.count_eq_card_filter_range]

theorem periodic_count_mul (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (q : ℕ) :
    ((Ico 1 (1 + q * d)).filter P).card = q * ((range d).filter P).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 1 + (q + 1) * d = (1 + q * d) + d := by ring
    have hle1 : 1 ≤ 1 + q * d := Nat.le_add_right 1 _
    have hle2 : 1 + q * d ≤ 1 + q * d + d := Nat.le_add_right _ _
    rw [e, ← Finset.Ico_union_Ico_eq_Ico hle1 hle2, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, periodic_count_mul_aux1 P d hper (1 + q * d)]
    ring

theorem periodic_window (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s r : ℕ) (hr : r ≤ d) :
    ((Ico s (s + r)).filter P).card ≤ ((range d).filter P).card := by
  rw [← periodic_count_mul_aux1 P d hper s]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))

theorem periodic_count_nat (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (x : ℕ) :
    x / d * ((range d).filter P).card ≤ ((Icc 1 x).filter P).card ∧
      ((Icc 1 x).filter P).card ≤
        x / d * ((range d).filter P).card + ((range d).filter P).card := by
  have hI : Icc 1 x = Ico 1 (1 + x / d * d) ∪ Ico (1 + x / d * d) (1 + x / d * d + x % d) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    have h := Nat.div_add_mod' x d
    omega
  have hsplit : (Icc 1 x).filter P = (Ico 1 (1 + x / d * d)).filter P ∪
      (Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P := by
    rw [hI, Finset.filter_union]
  have hA := periodic_count_mul P d hper (x / d)
  have hB := periodic_window P d hper (1 + x / d * d) (x % d) (Nat.mod_lt x hd).le
  have hU := Finset.card_union_le ((Ico 1 (1 + x / d * d)).filter P)
    ((Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P)
  have hL := Finset.card_le_card (Finset.subset_union_left
    (s₁ := (Ico 1 (1 + x / d * d)).filter P)
    (s₂ := (Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P))
  rw [← hsplit] at hU hL
  constructor <;> omega

theorem periodic_count (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (x : ℕ) :
    |(((Icc 1 x).filter P).card : ℝ) - x * ((((range d).filter P).card : ℝ) / d)| ≤
      (((range d).filter P).card : ℝ) := by
  obtain ⟨h1, h2⟩ := periodic_count_nat P d hd hper x
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  have hq := Nat.div_add_mod' x d
  have hr := Nat.mod_lt x hd
  have h1R : ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) ≤
      (((Icc 1 x).filter P).card : ℝ) := by
    exact_mod_cast h1
  have h2R : (((Icc 1 x).filter P).card : ℝ) ≤
      ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) + (((range d).filter P).card : ℝ) := by
    exact_mod_cast h2
  have hxR : (x : ℝ) = ((x / d : ℕ) : ℝ) * d + ((x % d : ℕ) : ℝ) := by
    exact_mod_cast hq.symm
  have hcd : (((range d).filter P).card : ℝ) ≤ d := by
    have := Finset.card_filter_le (range d) P
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hrd : ((x % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ ((x % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcdiv0 : (0 : ℝ) ≤ (((range d).filter P).card : ℝ) / d :=
    div_nonneg (Nat.cast_nonneg _) hdR.le
  have hE : (d : ℝ) * ((((range d).filter P).card : ℝ) / d) = (((range d).filter P).card : ℝ) := by
    field_simp
  have he0 : 0 ≤ ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) :=
    mul_nonneg hr0 hcdiv0
  have he1 : ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) ≤
      (((range d).filter P).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hrd hcdiv0
    linarith
  have hkey : (x : ℝ) * ((((range d).filter P).card : ℝ) / d) =
      ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) +
        ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) := by
    rw [hxR]
    linear_combination ((x / d : ℕ) : ℝ) * hE
  rw [abs_le]
  constructor <;> linarith

theorem cnt_bound (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W)
    (S : Finset ℕ) (hS : S ⊆ W) (x : ℕ) :
    |∑ k ∈ Icc 1 x, ind A M S k - x * ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ))| ≤
      (A.card : ℝ) ^ S.card := by
  have hdpos : 0 < ∏ b ∈ S, b := Finset.prod_pos (fun b hb => by
    have := (hadm.2.2 b (hS hb)).1
    omega)
  have key : ∀ k, ∀ b ∈ S, ∀ a, Hit b a M (k + ∏ c ∈ S, c) ↔ Hit b a M k := by
    intro k b hb a
    have hbd : b ∣ ∏ c ∈ S, c := Finset.dvd_prod_of_mem (fun c => c) hb
    have h := hit_mod_of_dvd b (∏ c ∈ S, c) a M (k + ∏ c ∈ S, c) hbd
    rw [Nat.add_mod_right, hit_mod_of_dvd b (∏ c ∈ S, c) a M k hbd] at h
    exact h.symm
  have hper : ∀ k, (∀ b ∈ S, ∃ a ∈ A, Hit b a M (k + ∏ c ∈ S, c)) ↔
      (∀ b ∈ S, ∃ a ∈ A, Hit b a M k) := by
    intro k
    constructor
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mp hd⟩
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mpr hd⟩
  have hpc := periodic_count (fun k => ∀ b ∈ S, ∃ a ∈ A, Hit b a M k) (∏ c ∈ S, c) hdpos hper x
  have hcard : ((((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, Hit b a M k)).card : ℕ) : ℝ) =
      (A.card : ℝ) ^ S.card := by
    rw [period_card A N M W hadm S hS]
    push_cast
    ring
  have hprod : ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ)) =
      (A.card : ℝ) ^ S.card / ((∏ b ∈ S, b : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  simp only [ind, Finset.sum_boole]
  rw [hprod]
  rw [hcard] at hpc
  exact hpc

/- ## Block P: sums of products of block weights -/

theorem ind_union (A : Finset ℕ) (M : Exclusions) (R S : Finset ℕ) (k : ℕ) :
    ind A M (R ∪ S) k = ind A M R k * ind A M S k := by
  simp only [ind, Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem block_lhs (A : Finset ℕ) (M : Exclusions) (R P : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → ℝ) (x : ℕ) :
    ∑ k ∈ Icc 1 x, ind A M R k * (F k * phi A M P c k) =
      ∑ S ∈ P.powerset, c S.card * ∑ k ∈ Icc 1 x, ind A M (R ∪ S) k * F k := by
  have h : ∀ k, ind A M R k * (F k * phi A M P c k) =
      ∑ S ∈ P.powerset, c S.card * (ind A M (R ∪ S) k * F k) := by
    intro k
    simp only [phi, Finset.mul_sum, ind_union]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  simp only [h, Finset.mul_sum]
  exact Finset.sum_comm

theorem block_rhs (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (δ X : ℝ) :
    X * (∏ b ∈ R, (g / (b : ℝ))) * (δ * dens g P c) =
      ∑ S ∈ P.powerset, c S.card * (X * (∏ b ∈ R ∪ S, (g / (b : ℝ))) * δ) := by
  simp only [dens, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.prod_union (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP)]
  ring

theorem block_err (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (E : ℝ) :
    ∑ S ∈ P.powerset, |c S.card| * (g ^ (R ∪ S).card * E) = g ^ R.card * (E * mass g P c) := by
  simp only [mass, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP),
    pow_add]
  ring

theorem block_step (A : Finset ℕ) (M : Exclusions) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ)
    (F : ℕ → ℝ) (δ E : ℝ) (x : ℕ)
    (h : ∀ S, S ⊆ P → |∑ k ∈ Icc 1 x, ind A M (R ∪ S) k * F k
        - x * (∏ b ∈ R ∪ S, ((A.card : ℝ) / (b : ℝ))) * δ| ≤ (A.card : ℝ) ^ (R ∪ S).card * E) :
    |∑ k ∈ Icc 1 x, ind A M R k * (F k * phi A M P c k)
        - x * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * (δ * dens A.card P c)| ≤
      (A.card : ℝ) ^ R.card * (E * mass A.card P c) := by
  rw [block_lhs, block_rhs _ _ _ hRP, ← block_err _ _ _ hRP, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (abs_nonneg _)

theorem prod_main (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (x n : ℕ) (R : Finset ℕ) (hR : R ⊆ W) (hRP : ∀ j, j < n → Disjoint R (P j)) :
    |∑ k ∈ Icc 1 x, ind A M R k * ∏ j ∈ range n, phi A M (P j) (c j) k
        - x * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      (A.card : ℝ) ^ R.card * ∏ j ∈ range n, mass A.card (P j) (c j) := by
  induction n generalizing R with
  | zero =>
    simp only [Finset.prod_range_zero, mul_one]
    exact cnt_bound A N M W hadm R hR x
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact block_step A M R (P n) (hRP n (Nat.lt_succ_self n)) (c n)
      (fun k => ∏ j ∈ range n, phi A M (P j) (c j) k)
      (∏ j ∈ range n, dens A.card (P j) (c j)) (∏ j ∈ range n, mass A.card (P j) (c j)) x
      (fun S hS => ih (R ∪ S) (Finset.union_subset hR (hS.trans (hPW n)))
        (fun j hj => Finset.disjoint_union_left.mpr
          ⟨hRP j (by omega), Finset.disjoint_of_subset_left hS (hdisj n j (by omega))⟩))

theorem sum_prod_phi (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (x n : ℕ) :
    |∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (c j) k
        - x * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      ∏ j ∈ range n, mass A.card (P j) (c j) := by
  have h := prod_main A N M W hadm P hPW hdisj c x n ∅ (Finset.empty_subset _)
    (fun j _ => Finset.disjoint_empty_left _)
  simpa [ind] using h

/- ## Block B: pointwise Bonferroni and Hooley inequalities -/

theorem phi_eq_sum (A : Finset ℕ) (M : Exclusions) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    phi A M P c k =
      ∑ S ∈ (P.filter (fun b => ∃ a ∈ A, Hit b a M k)).powerset, c S.card := by
  simp only [phi, ind, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩

theorem phi_eq_choose (A : Finset ℕ) (M : Exclusions) (P : Finset ℕ) (c : ℕ → ℝ) (k L : ℕ)
    (hL : nu A M P k ≤ L) :
    phi A M P c k = ∑ i ∈ range (L + 1), c i * ((nu A M P k).choose i : ℝ) := by
  have hc : (P.filter (fun b => ∃ a ∈ A, Hit b a M k)).card = nu A M P k := rfl
  have hsub : Finset.range (nu A M P k + 1) ⊆ Finset.range (L + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [phi_eq_sum, Finset.sum_powerset_apply_card, hc, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [nsmul_eq_mul, mul_comm]
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (show nu A M P k < i by omega), zero_smul]

theorem phiU_eq (A : Finset ℕ) (M : Exclusions) (P : Finset ℕ) (m k : ℕ) :
    phi A M P (cU m) k = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((nu A M P k).choose i : ℝ) := by
  have hL : nu A M P k ≤ nu A M P k + m := Nat.le_add_right _ _
  rw [phi_eq_choose A M P (cU m) k (nu A M P k + m) hL]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (nu A M P k + m + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ m := by
      rw [Finset.mem_range] at hi
      omega
    simp only [cU, if_pos hi']
  · intro i _ hi
    have hi' : ¬ i ≤ m := by
      rw [Finset.mem_range, not_lt] at hi
      omega
    simp only [cU, if_neg hi', zero_mul]

theorem phiE_eq (A : Finset ℕ) (M : Exclusions) (P : Finset ℕ) (m k : ℕ) :
    phi A M P (cE m) k = ((nu A M P k).choose (m + 1) : ℝ) := by
  rw [phi_eq_choose A M P (cE m) k (nu A M P k + (m + 1)) (Nat.le_add_right _ _)]
  rw [Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi
    simp [cE, hi]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_range]
    omega

theorem alt_choose_bounds (m n : ℕ) (hm : Even m) :
    (if n = 0 then (1 : ℝ) else 0) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) ∧
      ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) ≤
        (if n = 0 then (1 : ℝ) else 0) + (n.choose (m + 1) : ℝ) := by
  rcases n with _ | n
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((0 : ℕ).choose i : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
        simp
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
    rw [hs]
    simp
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((n + 1).choose i : ℝ) = (n.choose m : ℝ) := by
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))
      push_cast at h2
      simpa [hm.neg_one_pow] using h2
    rw [hs, Nat.choose_succ_succ', if_neg (by omega : ¬ (n + 1 = 0))]
    have h0 : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (n.choose (m + 1) : ℝ) := Nat.cast_nonneg _
    push_cast
    constructor <;> linarith

theorem phiU_bounds (A : Finset ℕ) (M : Exclusions) (P : Finset ℕ) (m k : ℕ) (hm : Even m) :
    (if nu A M P k = 0 then (1 : ℝ) else 0) ≤ phi A M P (cU m) k ∧
      phi A M P (cU m) k ≤ (if nu A M P k = 0 then (1 : ℝ) else 0) + phi A M P (cE m) k := by
  rw [phiU_eq, phiE_eq]
  exact alt_choose_bounds m _ hm

theorem sum_prod_ite_succ (n : ℕ) (e u : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), ∏ i ∈ range (n + 1), (if i = j then e i else u i) =
      (∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i)) * u n
        + (∏ i ∈ range n, u i) * e n := by
  have h1 : ∀ j ∈ range n, (∏ i ∈ range (n + 1), (if i = j then e i else u i)) =
      (∏ i ∈ range n, (if i = j then e i else u i)) * u n := by
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    rw [Finset.prod_range_succ, if_neg (show ¬ (n = j) by omega)]
  have h2 : ∏ i ∈ range (n + 1), (if i = n then e i else u i) = (∏ i ∈ range n, u i) * e n := by
    rw [Finset.prod_range_succ, if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl (fun i hi => if_neg (show ¬ (i = n) by
      have := Finset.mem_range.mp hi
      omega))
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, ← Finset.sum_mul, h2]

theorem prod_ite_mul (n j : ℕ) (hj : j < n) (e u : ℕ → ℝ) :
    (∏ i ∈ range n, (if i = j then e i else u i)) * u j = e j * ∏ i ∈ range n, u i := by
  have hmem : j ∈ range n := Finset.mem_range.mpr hj
  have h1 : ∏ i ∈ (range n).erase j, (if i = j then e i else u i) =
      ∏ i ∈ (range n).erase j, u i :=
    Finset.prod_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))
  rw [← Finset.mul_prod_erase (range n) (fun i => if i = j then e i else u i) hmem,
    ← Finset.mul_prod_erase (range n) u hmem, h1, if_pos rfl]
  ring

theorem hooley (n : ℕ) (t u e : ℕ → ℝ) (h0 : ∀ j, 0 ≤ t j) (h1 : ∀ j, t j ≤ u j)
    (h2 : ∀ j, u j ≤ t j + e j) :
    ∏ j ∈ range n, u j - ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i) ≤
      ∏ j ∈ range n, t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : ∀ j, 0 ≤ u j := fun j => le_trans (h0 j) (h1 j)
    have he : ∀ j, 0 ≤ e j := fun j => by linarith [h0 j, h1 j, h2 j]
    have hU : 0 ≤ ∏ i ∈ range n, u i := Finset.prod_nonneg (fun i _ => hu i)
    have hS : 0 ≤ ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i) :=
      Finset.sum_nonneg (fun j _ => Finset.prod_nonneg (fun i _ => by
        split_ifs
        · exact he i
        · exact hu i))
    rw [sum_prod_ite_succ, Finset.prod_range_succ u n, Finset.prod_range_succ t n]
    nlinarith [mul_le_mul_of_nonneg_right ih (h0 n), mul_nonneg hU (sub_nonneg.mpr (h2 n)),
      mul_nonneg hS (sub_nonneg.mpr (h1 n))]

theorem ind_sift (A : Finset ℕ) (M : Exclusions) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j) (k : ℕ) :
    (if ∀ b ∈ W, ∀ a ∈ A, ¬ Hit b a M k then (1 : ℝ) else 0) =
      ∏ j ∈ range n, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) := by
  have hiff : (∀ b ∈ W, ∀ a ∈ A, ¬ Hit b a M k) ↔ (∀ j ∈ range n, nu A M (P j) k = 0) := by
    constructor
    · intro h j hj
      unfold nu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hex
      obtain ⟨a, ha, hdiv⟩ := hex
      exact h b (hPW j hb) a ha hdiv
    · intro h b hb a ha hdiv
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      have h0 := h j (Finset.mem_range.mpr hj)
      have hpos : 0 < nu A M (P j) k := by
        unfold nu
        apply Finset.card_pos.mpr
        exact ⟨b, Finset.mem_filter.mpr ⟨hbj, a, ha, hdiv⟩⟩
      omega
  rw [Finset.prod_boole]
  by_cases h : ∀ b ∈ W, ∀ a ∈ A, ¬ Hit b a M k
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

theorem sift_pointwise (A : Finset ℕ) (M : Exclusions) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (k : ℕ) :
    ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
        - ∑ j ∈ range n, ∏ i ∈ range n,
            phi A M (P i) (if i = j then cE (m i) else cU (m i)) k ≤
      (if ∀ b ∈ W, ∀ a ∈ A, ¬ Hit b a M k then (1 : ℝ) else 0) := by
  rw [ind_sift A M W P n hPW hcov k]
  have h0 : ∀ j, (0 : ℝ) ≤ (if nu A M (P j) k = 0 then (1 : ℝ) else 0) := fun j => by
    split_ifs <;> norm_num
  have h1 : ∀ j, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) ≤ phi A M (P j) (cU (m j)) k :=
    fun j => (phiU_bounds A M (P j) (m j) k (hm j)).1
  have h2 : ∀ j, phi A M (P j) (cU (m j)) k ≤
      (if nu A M (P j) k = 0 then (1 : ℝ) else 0) + phi A M (P j) (cE (m j)) k :=
    fun j => (phiU_bounds A M (P j) (m j) k (hm j)).2
  have key : ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
      - ∑ j ∈ range n, ∏ i ∈ range n,
          (if i = j then phi A M (P i) (cE (m i)) k else phi A M (P i) (cU (m i)) k)
      ≤ ∏ j ∈ range n, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) :=
    hooley n (fun j => if nu A M (P j) k = 0 then (1 : ℝ) else 0)
      (fun j => phi A M (P j) (cU (m j)) k) (fun j => phi A M (P j) (cE (m j)) k) h0 h1 h2
  have hc : ∑ j ∈ range n, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      = ∑ j ∈ range n, ∏ i ∈ range n,
          (if i = j then phi A M (P i) (cE (m i)) k else phi A M (P i) (cU (m i)) k) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hc]
  exact key

theorem sieve_sum (A : Finset ℕ) (M : Exclusions) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (x : ℕ) :
    ∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
        - ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n,
            phi A M (P i) (if i = j then cE (m i) else cU (m i)) k ≤
      ((sift A M W x).card : ℝ) := by
  unfold sift
  rw [Finset.natCast_card_filter]
  have h : ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      = ∑ k ∈ Icc 1 x, ∑ j ∈ range n, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k :=
    Finset.sum_comm
  rw [h, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  exact sift_pointwise A M W P n hPW hcov m hm k

theorem sieve_lower (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W)
    (P : ℕ → Finset ℕ) (n : ℕ) (hPW : ∀ j, P j ⊆ W)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (x : ℕ) :
    x * (∏ j ∈ range n, dens A.card (P j) (cU (m j))
          - ∑ j ∈ range n, ∏ i ∈ range n,
              dens A.card (P i) (if i = j then cE (m i) else cU (m i)))
        - (∏ j ∈ range n, mass A.card (P j) (cU (m j))
          + ∑ j ∈ range n, ∏ i ∈ range n,
              mass A.card (P i) (if i = j then cE (m i) else cU (m i))) ≤
      ((sift A M W x).card : ℝ) := by
  have h0 : |∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
      - x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))| ≤
        ∏ j ∈ range n, mass A.card (P j) (cU (m j)) :=
    sum_prod_phi A N M W hadm P hPW hdisj (fun j => cU (m j)) x n
  have h1 : ∀ j, |∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      - x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))| ≤
        ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) :=
    fun j => sum_prod_phi A N M W hadm P hPW hdisj (fun i => if i = j then cE (m i) else cU (m i)) x n
  have hs := sieve_sum A M W P n hPW hcov m hm x
  have hl : x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
      - ∏ j ∈ range n, mass A.card (P j) (cU (m j))
      ≤ ∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k := by
    have := (abs_le.mp h0).1
    linarith
  have hu : ∀ j, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      ≤ x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) := by
    intro j
    have := (abs_le.mp (h1 j)).2
    linarith
  have hsumu : ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      ≤ ∑ j ∈ range n, (x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i))) :=
    Finset.sum_le_sum (fun j _ => hu j)
  have hsplit : ∑ j ∈ range n, (x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)))
      = x * ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∑ j ∈ range n, ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hD : x * (∏ j ∈ range n, dens A.card (P j) (cU (m j))
      - ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i)))
      = x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
        - x * ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i)) :=
    mul_sub _ _ _
  linarith

/- ## Block R: the remainder -/

theorem mass_nonneg (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ) (c : ℕ → ℝ) : 0 ≤ mass g P c := by
  unfold mass
  exact Finset.sum_nonneg (fun S _ => mul_nonneg (abs_nonneg _) (pow_nonneg hg _))

theorem mass_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    mass g P c = ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|c i| * g ^ i) := by
  unfold mass
  rw [Finset.sum_powerset_apply_card (fun i => |c i| * g ^ i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nsmul_eq_mul]

theorem choose_sum_le (p m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ range (m + 2), (p.choose i : ℝ) * t ^ i ≤ (1 + t * p) ^ (m + 1) := by
  rw [add_comm 1, add_pow (t * (p : ℝ)) 1 (m + 1)]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m + 1 := by
    rw [Finset.mem_range] at hi
    omega
  have h1 : (p.choose i : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow p i
  have h2 : (1 : ℝ) ≤ ((m + 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi'
  have h3 : 0 ≤ t ^ i := pow_nonneg ht i
  have h4 : (p.choose i : ℝ) * t ^ i ≤ (p : ℝ) ^ i * t ^ i := mul_le_mul_of_nonneg_right h1 h3
  have h5 : t ^ i * (p : ℝ) ^ i * 1 ≤ t ^ i * (p : ℝ) ^ i * ((m + 1).choose i : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 (pow_nonneg (Nat.cast_nonneg p) i))
  rw [one_pow, mul_one, mul_pow]
  nlinarith [h4, h5]

theorem mass_le (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ) (m : ℕ) :
    mass g P (cU m) + mass g P (cE m) ≤ (1 + g * P.card) ^ (m + 1) := by
  have hterm : ∀ i, (P.card.choose i : ℝ) * (|cU m i| * g ^ i) + (P.card.choose i : ℝ) * (|cE m i| * g ^ i)
      = if i ≤ m + 1 then (P.card.choose i : ℝ) * g ^ i else 0 := by
    intro i
    unfold cU cE
    by_cases h1 : i ≤ m
    · have h2 : i ≠ m + 1 := by omega
      have h3 : i ≤ m + 1 := by omega
      simp [h1, h2, h3, abs_pow]
    · by_cases h2 : i = m + 1
      · subst h2
        simp [abs_pow]
      · have h3 : ¬ i ≤ m + 1 := by omega
        simp [h1, h2, h3]
  rw [mass_eq, mass_eq, ← Finset.sum_add_distrib]
  calc ∑ i ∈ range (P.card + 1), ((P.card.choose i : ℝ) * (|cU m i| * g ^ i) + (P.card.choose i : ℝ) * (|cE m i| * g ^ i))
      = ∑ i ∈ range (P.card + 1), (if i ≤ m + 1 then (P.card.choose i : ℝ) * g ^ i else 0) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i ∈ (range (P.card + 1)).filter (fun i => i ≤ m + 1), (P.card.choose i : ℝ) * g ^ i :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ range (m + 2), (P.card.choose i : ℝ) * g ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
        · intro i _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg _)
    _ ≤ (1 + g * (P.card : ℝ)) ^ (m + 1) := choose_sum_le P.card m g hg

theorem prod_add_ge (n : ℕ) (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    ∏ j ∈ range n, a j + ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then b i else a i) ≤
      ∏ j ∈ range n, (a j + b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : 0 ≤ ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then b i else a i) := by
      apply Finset.sum_nonneg
      intro j _
      apply Finset.prod_nonneg
      intro i _
      split_ifs
      · exact hb i
      · exact ha i
    rw [sum_prod_ite_succ n b a]
    simp only [Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg (ha n) (hb n)), mul_nonneg hS (hb n)]

theorem one_add_le (g Z : ℕ) (hZ : 2 ≤ Z) : 1 + g * Z ≤ Z ^ (g + 1) := by
  induction g with
  | zero => simp; omega
  | succ g ih =>
    have h1 : Z ≤ Z ^ (g + 1) := le_self_pow (by omega) (by omega)
    have h3 : 2 * Z ^ (g + 1) ≤ Z * Z ^ (g + 1) := Nat.mul_le_mul_right _ hZ
    have h4 : Z ^ (g + 1 + 1) = Z * Z ^ (g + 1) := by ring
    rw [h4]
    nlinarith [ih, h1, h3]

theorem wsum_le (c n : ℕ) :
    ∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j)) ≤ 2 ^ (n + 1) * (c + 4) := by
  have key : ∀ n : ℕ, (∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j))) + 2 * c + 4 * n + 8
      = 2 ^ (n + 1) * (c + 4) := by
    intro n
    induction n with
    | zero => simp; ring
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have h : ∀ j ∈ range n, 2 ^ (j + 1 + 1) * (c + 2 * (n + 1 - (j + 1)))
          = 2 * (2 ^ (j + 1) * (c + 2 * (n - j))) := by
        intro j _
        have hj : n + 1 - (j + 1) = n - j := by omega
        rw [hj]
        ring
      rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
      simp only [Nat.sub_zero, zero_add, pow_one]
      rw [pow_succ 2 (n + 1)]
      nlinarith [ih]
  linarith [key n]

theorem mm_even (a n j : ℕ) : Even (mm a n j) := by
  unfold mm
  exact even_two_mul _

theorem rem_factor (g a n j : ℕ) (P : Finset ℕ) (hP : P.card ≤ hi j) :
    (1 + (g : ℝ) * P.card) ^ (mm a n j + 1) ≤
      (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
  have h2 : 2 ≤ hi j := by
    unfold hi
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hn : 1 + g * P.card ≤ (hi j) ^ (g + 1) :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left g hP) 1) (one_add_le g (hi j) h2)
  have hR : (1 + (g : ℝ) * P.card) ≤ ((hi j : ℕ) : ℝ) ^ (g + 1) := by exact_mod_cast hn
  have hmm : mm a n j + 1 = (2 * a + 1) + 2 * (n - j) := by
    unfold mm
    omega
  have hhi : ((hi j : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (j + 1)) := by
    unfold hi
    norm_num
  calc (1 + (g : ℝ) * P.card) ^ (mm a n j + 1)
      ≤ (((hi j : ℕ) : ℝ) ^ (g + 1)) ^ (mm a n j + 1) :=
        pow_le_pow_left₀ (by positivity) hR _
    _ = (2 : ℝ) ^ (2 ^ (j + 1) * ((g + 1) * (mm a n j + 1))) := by
        rw [hhi, ← pow_mul, ← pow_mul]
    _ ≤ (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        apply pow_le_pow_right₀ (by norm_num)
        rw [← hmm]
        apply le_of_eq
        ring

theorem rem_bound (g a n : ℕ) (P : ℕ → Finset ℕ) (hP : ∀ j, (P j).card ≤ hi j) :
    ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1) ≤
      ((2 : ℝ) ^ 2 ^ n) ^ (2 * (g + 1) * (2 * a + 5)) := by
  have hE : ∑ j ∈ range n, (g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))
      ≤ 2 ^ n * (2 * (g + 1) * (2 * a + 5)) := by
    rw [← Finset.mul_sum]
    calc (g + 1) * ∑ j ∈ range n, 2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j))
        ≤ (g + 1) * (2 ^ (n + 1) * (2 * a + 1 + 4)) :=
          Nat.mul_le_mul_left _ (wsum_le (2 * a + 1) n)
      _ = 2 ^ n * (2 * (g + 1) * (2 * a + 5)) := by ring
  calc ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1)
      ≤ ∏ j ∈ range n, (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) :=
        Finset.prod_le_prod (fun j _ => by positivity)
          (fun j _ => rem_factor g a n j (P j) (hP j))
    _ = (2 : ℝ) ^ (∑ j ∈ range n, (g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ (2 : ℝ) ^ (2 ^ n * (2 * (g + 1) * (2 * a + 5))) :=
        pow_le_pow_right₀ (by norm_num) hE
    _ = ((2 : ℝ) ^ 2 ^ n) ^ (2 * (g + 1) * (2 * a + 5)) := by rw [← pow_mul]

/- ## Block M: the main term -/

theorem esym_zero (t : ℕ → ℝ) (P : Finset ℕ) : esym t P 0 = 1 := by
  unfold esym
  simp

theorem esym_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (i : ℕ) :
    esym t (insert b P) (i + 1) = esym t P (i + 1) + t b * esym t P i := by
  have hdisj : Disjoint (P.powersetCard (i + 1)) ((P.powersetCard i).image (insert b)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS'
    exact hb ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self b T))
  have hinj : Set.InjOn (insert b) ((P.powersetCard i : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h')
    have hT'b : b ∉ T' := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT')).1 h')
    have h1 : (insert b T).erase b = (insert b T').erase b := by rw [h]
    rwa [Finset.erase_insert hTb, Finset.erase_insert hT'b] at h1
  unfold esym
  rw [Finset.powersetCard_succ_insert hb, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp hT).1 h')
  rw [Finset.prod_insert hTb]

theorem esym_nonneg (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    0 ≤ esym t P i := by
  unfold esym
  apply Finset.sum_nonneg
  intro S hS
  apply Finset.prod_nonneg
  intro b hb
  exact ht b ((Finset.mem_powersetCard.mp hS).1 hb)

theorem dens_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    dens g P c = ∑ i ∈ range (P.card + 1), c i * esym (fun b => g / (b : ℝ)) P i := by
  unfold dens esym
  have hmaps : ∀ S ∈ P.powerset, S.card ∈ range (P.card + 1) := fun S hS => by
    rw [Finset.mem_range]
    have := Finset.card_le_card (Finset.mem_powerset.mp hS)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.powersetCard_eq_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

theorem dens_cU (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cU m) = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
  have hz : ∀ x, P.card < x → esym (fun b => g / (b : ℝ)) P x = 0 := by
    intro x hx
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hx, Finset.sum_empty]
  rw [dens_eq]
  calc ∑ i ∈ range (P.card + 1), cU m i * esym (fun b => g / (b : ℝ)) P i
      = ∑ i ∈ range (P.card + m + 2), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [Finset.mem_range, not_lt] at hx
          rw [hz x (by omega), mul_zero]
    _ = ∑ i ∈ range (m + 1), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        symm
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [Finset.mem_range, not_lt] at hx
          simp [cU, show ¬ x ≤ m by omega]
    _ = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ≤ m := by
          simp only [Finset.mem_range] at hx
          omega
        simp [cU, hx']

theorem dens_cE (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cE m) = esym (fun b => g / (b : ℝ)) P (m + 1) := by
  rw [dens_eq, Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi
    simp [cE, hi]
  · intro hn
    have hn' : P.card < m + 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hn', Finset.sum_empty]
    simp

theorem altsum_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (m : ℕ) :
    ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t (insert b P) i =
      ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t P i
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
  have e1 : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t (insert b P) (i + 1)
      = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t P (i + 1)
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [esym_insert t P b hb i]
    ring
  rw [show m + 2 = m + 1 + 1 from rfl]
  rw [Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t (insert b P) i) (m + 1),
    Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t P i) (m + 1)]
  rw [e1]
  simp only [esym_zero]
  ring

theorem bonf_aux1 (t : ℕ → ℝ) (i : ℕ) : esym t ∅ (i + 1) = 0 := by
  unfold esym
  rw [Finset.powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < i + 1 by simp)]
  simp

theorem bonf_aux2 (t : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t ∅ i = 1 := by
  rw [Finset.sum_range_succ']
  simp [bonf_aux1, esym_zero]

theorem bonf (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b ≤ 1) (m : ℕ) :
    (Even m → ∏ b ∈ P, (1 - t b) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i) ∧
      (Odd m → ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i ≤ ∏ b ∈ P, (1 - t b)) := by
  revert ht m
  refine Finset.induction_on P ?_ ?_
  · intro ht m
    rw [Finset.prod_empty, bonf_aux2]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · intro b P hb ih ht m
    have htb : 0 ≤ t b ∧ t b ≤ 1 := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c ∧ t c ≤ 1 := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    rw [Finset.prod_insert hb]
    have hP1 : ∏ c ∈ P, (1 - t c) ≤ 1 :=
      Finset.prod_le_one (fun c hc => by linarith [(hPt c hc).2])
        (fun c hc => by linarith [(hPt c hc).1])
    have hP0 : 0 ≤ ∏ c ∈ P, (1 - t c) :=
      Finset.prod_nonneg (fun c hc => by linarith [(hPt c hc).2])
    cases m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, esym_zero, pow_zero, one_mul]
      refine ⟨fun _ => ?_, fun h => absurd (Nat.odd_iff.mp h) (by norm_num)⟩
      nlinarith [mul_nonneg htb.1 hP0]
    | succ m' =>
      have hA : ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t (insert b P) i =
          ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t P i
            - t b * ∑ i ∈ range (m' + 1), (-1 : ℝ) ^ i * esym t P i :=
        altsum_insert t P b hb m'
      have ihA := ih hPt (m' + 1)
      have ihB := ih hPt m'
      rw [hA]
      rcases Nat.even_or_odd m' with he | ho
      · have hodd : Odd (m' + 1) := he.add_one
        refine ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hodd), fun _ => ?_⟩
        nlinarith [ihA.2 hodd, ihB.1 he, mul_nonneg htb.1 (sub_nonneg.2 (ihB.1 he))]
      · have hev : Even (m' + 1) := ho.add_one
        refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_odd_iff_even.mpr hev)⟩
        nlinarith [ihA.1 hev, ihB.2 ho, mul_nonneg htb.1 (sub_nonneg.2 (ihB.2 ho))]

theorem pow_succ_add_le (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (i : ℕ) :
    s ^ (i + 1) + (i + 1) * u * s ^ i ≤ (s + u) ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hs hu)
    have h2 : 0 ≤ ((k : ℝ) + 1) * u * u * s ^ k := by positivity
    have e1 : (s + u) ^ (k + 1 + 1) = (s + u) ^ (k + 1) * (s + u) := pow_succ _ _
    have e2 : s ^ (k + 1 + 1) = s ^ k * s * s := by ring
    have e3 : s ^ (k + 1) = s ^ k * s := by ring
    rw [e3] at h1
    rw [e1, e2, e3]
    nlinarith [h1, h2]

theorem esym_le (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    esym t P i ≤ (∑ b ∈ P, t b) ^ i / (i.factorial : ℝ) := by
  revert ht i
  refine Finset.induction_on P ?_ ?_
  · intro ht i
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [bonf_aux1]
      simp
  · intro b P hb ih ht i
    have htb : 0 ≤ t b := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    have hS : 0 ≤ ∑ c ∈ P, t c := Finset.sum_nonneg hPt
    rw [Finset.sum_insert hb]
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [esym_insert t P b hb k]
      have ih1 := ih hPt (k + 1)
      have ih0 := ih hPt k
      have key := pow_succ_add_le (∑ c ∈ P, t c) (t b) hS htb k
      have hF : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have eq1 : (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
          + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ))
          = ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
              / ((k + 1).factorial : ℝ) := by
        rw [hfac]
        field_simp
      have hle : ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
            / ((k + 1).factorial : ℝ)
          ≤ (t b + ∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hF.le
        rw [add_comm (t b) (∑ c ∈ P, t c)]
        exact key
      calc esym t P (k + 1) + t b * esym t P k
          ≤ (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
              + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left ih0 htb)
        _ = _ := eq1
        _ ≤ _ := hle

theorem one_sub_ge_exp (G t : ℝ) (hG : 0 ≤ G) (ht : 0 ≤ t) (h : t * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * t)) ≤ 1 - t := by
  have h1 : 0 ≤ 1 - t := by nlinarith
  have h2 := Real.add_one_le_exp ((G + 1) * t)
  have key : 1 ≤ (1 - t) * Real.exp ((G + 1) * t) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h1, mul_nonneg ht (sub_nonneg.mpr h)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem V_ge_exp (G : ℝ) (hG : 0 ≤ G) (t : ℕ → ℝ) (P : Finset ℕ)
    (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * ∑ b ∈ P, t b)) ≤ ∏ b ∈ P, (1 - t b) := by
  have hsum : -((G + 1) * ∑ b ∈ P, t b) = ∑ b ∈ P, -((G + 1) * t b) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_le_prod (fun b _ => Real.exp_nonneg _)
    (fun b hb => one_sub_ge_exp G (t b) hG (ht b hb).1 (ht b hb).2)

theorem block_V (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W) (P : Finset ℕ)
    (hP : P ⊆ W) (m : ℕ) (hm : Even m) :
    0 < ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ∧
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤ dens A.card P (cU m) := by
  have hbd : ∀ b ∈ P, (A.card : ℝ) < (b : ℝ) ∧ 0 < (b : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M W hadm b (hP hb)
    have h2 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    exact ⟨h2, lt_of_le_of_lt (Nat.cast_nonneg _) h2⟩
  constructor
  · apply Finset.prod_pos
    intro b hb
    have h3 : (A.card : ℝ) / (b : ℝ) < 1 := (div_lt_one (hbd b hb).2).mpr (hbd b hb).1
    linarith
  · rw [dens_cU]
    exact (bonf (fun b => (A.card : ℝ) / (b : ℝ)) P
      (fun b hb => ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (hbd b hb).2).mpr (hbd b hb).1.le⟩) m).1 hm

theorem block_eps_num (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ)
    (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) (m : ℕ) :
    0 ≤ dens g P (cE m) ∧
      dens g P (cE m) ≤ (18 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hnn : ∀ b ∈ P, 0 ≤ g / (b : ℝ) := fun b _ => div_nonneg hg (Nat.cast_nonneg _)
  rw [dens_cE]
  refine ⟨esym_nonneg _ P hnn (m + 1), ?_⟩
  have e : ∑ b ∈ P, g / (b : ℝ) = g * ∑ b ∈ P, 1 / (b : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hs : ∑ b ∈ P, g / (b : ℝ) ≤ 18 * g := by
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum hg
    linarith
  have hs0 : 0 ≤ ∑ b ∈ P, g / (b : ℝ) := Finset.sum_nonneg hnn
  calc esym (fun b => g / (b : ℝ)) P (m + 1)
      ≤ (∑ b ∈ P, g / (b : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := esym_le _ P hnn (m + 1)
    _ ≤ (18 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      gcongr

theorem block_V_exp (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W)
    (P : Finset ℕ) (hP : P ⊆ W) (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) :
    Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) ≤
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
  have hcond : ∀ b ∈ P, 0 ≤ (A.card : ℝ) / (b : ℝ) ∧
      (A.card : ℝ) / (b : ℝ) * ((A.card : ℝ) + 1) ≤ (A.card : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M W hadm b (hP hb)
    have h3 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    have h2 : (A.card : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
    have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h3
    refine ⟨div_nonneg (Nat.cast_nonneg _) hb0.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hV := V_ge_exp (A.card : ℝ) (Nat.cast_nonneg _) (fun b => (A.card : ℝ) / (b : ℝ)) P hcond
  have hsum' : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) ≤ 18 * (A.card : ℝ) := by
    have e : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) = (A.card : ℝ) * ∑ b ∈ P, 1 / (b : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) A.card)
    linarith
  have hle : Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) ≤
      Real.exp (-(((A.card : ℝ) + 1) * ∑ b ∈ P, (A.card : ℝ) / (b : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsum' (by positivity : (0 : ℝ) ≤ (A.card : ℝ) + 1)
    linarith
  exact le_trans hle hV

theorem block_eps (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W) (P : Finset ℕ)
    (hP : P ⊆ W) (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) (m : ℕ) :
    0 ≤ dens A.card P (cE m) ∧
      dens A.card P (cE m) / ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤
        (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) := by
  obtain ⟨h0, hle⟩ := block_eps_num (A.card : ℝ) (Nat.cast_nonneg _) P hsum m
  have hV := block_V A N M W hadm P hP 0 ⟨0, rfl⟩
  have hVe := block_V_exp A N M W hadm P hP hsum
  refine ⟨h0, ?_⟩
  have h1 : Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
      Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 1 ≤ Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hVe (Real.exp_pos (((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))).le
    linarith
  have hQ : 0 ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hV.1]
  calc dens (A.card : ℝ) P (cE m)
      ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := hle
    _ ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          (Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ))) := le_mul_of_one_le_right hQ h2
    _ = (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by ring

theorem main_term (n : ℕ) (sg V ε : ℕ → ℝ) (hV : ∀ j, 0 < V j) (hsg : ∀ j, V j ≤ sg j)
    (hε : ∀ j, 0 ≤ ε j) (hsum : ∑ j ∈ range n, ε j / V j ≤ 1 / 2) :
    1 / 2 * ∏ j ∈ range n, V j ≤
      ∏ j ∈ range n, sg j - ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then ε i else sg i) := by
  have hP0 : 0 ≤ ∏ i ∈ range n, sg i :=
    Finset.prod_nonneg (fun i _ => le_trans (hV i).le (hsg i))
  have hX : ∀ j ∈ range n, (∏ i ∈ range n, (if i = j then ε i else sg i)) ≤
      ε j / V j * ∏ i ∈ range n, sg i := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hXnn : 0 ≤ ∏ i ∈ range n, (if i = j then ε i else sg i) :=
      Finset.prod_nonneg (fun i _ => by
        split_ifs
        · exact hε i
        · exact le_trans (hV i).le (hsg i))
    have hkey := prod_ite_mul n j hjn ε sg
    have hm : (∏ i ∈ range n, (if i = j then ε i else sg i)) * V j ≤
        (∏ i ∈ range n, (if i = j then ε i else sg i)) * sg j :=
      mul_le_mul_of_nonneg_left (hsg j) hXnn
    rw [div_mul_eq_mul_div, le_div_iff₀ (hV j)]
    linarith
  have hXsum : ∑ j ∈ range n, (∏ i ∈ range n, (if i = j then ε i else sg i)) ≤
      ∑ j ∈ range n, ε j / V j * ∏ i ∈ range n, sg i := Finset.sum_le_sum hX
  rw [← Finset.sum_mul] at hXsum
  have h2 : (∑ j ∈ range n, ε j / V j) * ∏ i ∈ range n, sg i ≤ 1 / 2 * ∏ i ∈ range n, sg i :=
    mul_le_mul_of_nonneg_right hsum hP0
  have hV' : ∏ i ∈ range n, V i ≤ ∏ i ∈ range n, sg i :=
    Finset.prod_le_prod (fun i _ => (hV i).le) (fun i _ => hsg i)
  linarith

/- ## Block D: pairwise coprime moduli are sparse -/

theorem lcmUpto_le (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ Real.exp (6 * (n : ℝ)) := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4 : Real.log 4 + 4 ≤ 6 := by
    have : (0.6931471808 : ℝ) < 1 := by norm_num
    linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith [mul_le_mul_of_nonneg_right h4 hn]

theorem prod_dvd_lcmUpto (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (n : ℕ)
    (hW : ∀ b ∈ W, 1 ≤ b ∧ b ≤ n) : (∏ b ∈ W, b) ∣ Nat.lcmUpto n := by
  have hrel : (W : Set ℕ).Pairwise (fun a b : ℕ => IsRelPrime a b) := fun a ha b hb hab =>
    Nat.coprime_iff_isRelPrime.mp (hco ha hb hab)
  have hdvd : ∀ b ∈ W, (fun b : ℕ => b) b ∣ Nat.lcmUpto n := by
    intro b hb
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr (hW b hb))
  exact Finset.prod_dvd_of_isRelPrime hrel hdvd

theorem dyadic_card (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (i : ℕ)
    (hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)) : (W.card : ℝ) * i ≤ 18 * 2 ^ i := by
  have hW' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ (i + 1) := fun b hb =>
    ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hW b hb).1), (hW b hb).2⟩
  have hnat : (2 ^ i) ^ W.card ≤ Nat.lcmUpto (2 ^ (i + 1)) := by
    calc (2 ^ i) ^ W.card ≤ ∏ b ∈ W, b :=
          Finset.pow_card_le_prod W (fun b => b) (2 ^ i) (fun b hb => (hW b hb).1.le)
      _ ≤ Nat.lcmUpto (2 ^ (i + 1)) :=
          Nat.le_of_dvd (Nat.lcmUpto_pos _) (prod_dvd_lcmUpto W hco _ hW')
  have hreal : ((2 : ℝ) ^ i) ^ W.card ≤ Real.exp (6 * (2 : ℝ) ^ (i + 1)) := by
    have h2 : (((2 ^ i) ^ W.card : ℕ) : ℝ) ≤ (Nat.lcmUpto (2 ^ (i + 1)) : ℝ) := by
      exact_mod_cast hnat
    have h3 := lcmUpto_le (2 ^ (i + 1))
    push_cast at h2 h3
    exact le_trans h2 h3
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at hlog
  have e : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
  rw [e] at hlog
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hc : 0 ≤ (W.card : ℝ) * i := by positivity
  have h3 : (W.card : ℝ) * i * (2 / 3) ≤ (W.card : ℝ) * i * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le hc
  nlinarith

theorem dyadic_sum (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (i : ℕ) (hi : 1 ≤ i)
    (hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)) : ∑ b ∈ W, (1 / (b : ℝ)) ≤ 18 / i := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hc := dyadic_card W hco i hW
  have hpos : (0 : ℝ) < 2 ^ i := by positivity
  have hle : ∀ b ∈ W, 1 / (b : ℝ) ≤ 1 / (2 : ℝ) ^ i := by
    intro b hb
    have h1 : (2 : ℝ) ^ i < b := by exact_mod_cast (hW b hb).1
    exact one_div_le_one_div_of_le hpos h1.le
  have hsum := Finset.sum_le_card_nsmul W (fun b => 1 / (b : ℝ)) (1 / (2 : ℝ) ^ i) hle
  rw [nsmul_eq_mul] at hsum
  have hfin : (W.card : ℝ) * (1 / (2 : ℝ) ^ i) ≤ 18 / i := by
    rw [mul_one_div, div_le_div_iff₀ hpos (by linarith)]
    linarith
  exact le_trans hsum hfin

theorem dyadic_cover (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) :
    ∃ i, i ∈ Ico (2 ^ j) (2 ^ (j + 1)) ∧ 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) := by
  have hp1 : 1 ≤ 2 ^ 2 ^ j := Nat.one_le_two_pow
  have hx1 : 2 ^ 2 ^ j ≤ b - 1 := by omega
  have hx0 : b - 1 ≠ 0 := by omega
  have hA : 2 ^ Nat.log 2 (b - 1) ≤ b - 1 := Nat.pow_log_le_self 2 hx0
  have hB : b - 1 < 2 ^ (Nat.log 2 (b - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hi1 : 2 ^ j < Nat.log 2 (b - 1) + 1 :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp (lt_of_le_of_lt hx1 hB)
  have hi2 : Nat.log 2 (b - 1) < 2 ^ (j + 1) :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp
      (lt_of_le_of_lt hA (lt_of_lt_of_le (by omega) h2))
  exact ⟨Nat.log 2 (b - 1), Finset.mem_Ico.mpr ⟨by omega, hi2⟩, by omega, by omega⟩

theorem dyadic_split (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) (f : ℝ)
    (hf : 0 ≤ f) :
    f ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by
  obtain ⟨i, hI, hlt, hle⟩ := dyadic_cover j b h1 h2
  calc f = (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by rw [if_pos ⟨hlt, hle⟩]
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) :=
      Finset.single_le_sum (f := fun i => if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0)
        (fun k _ => by split_ifs <;> linarith) hI

theorem superdyadic_sum (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (j : ℕ)
    (hW : ∀ b ∈ W, 2 ^ 2 ^ j < b ∧ b ≤ 2 ^ 2 ^ (j + 1)) : ∑ b ∈ W, (1 / (b : ℝ)) ≤ 18 := by
  have hstep : ∀ b ∈ W, (1 / (b : ℝ)) ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := by
    intro b hb
    have hb1 : 0 ≤ 1 / (b : ℝ) := by positivity
    exact dyadic_split j b (hW b hb).1 (hW b hb).2 _ hb1
  have hsum : ∑ b ∈ W, (1 / (b : ℝ)) ≤ ∑ b ∈ W, ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) :=
    Finset.sum_le_sum hstep
  rw [Finset.sum_comm] at hsum
  have hblock : ∀ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      ∑ b ∈ W, (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) ≤ 18 / 2 ^ j := by
    intro i hI
    have hI' : 2 ^ j ≤ i := (Finset.mem_Ico.mp hI).1
    have hpos : 1 ≤ i := le_trans Nat.one_le_two_pow hI'
    have hd := dyadic_sum (W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)))
      (Set.Pairwise.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hco) i hpos
      (fun b hb => (Finset.mem_filter.mp hb).2)
    rw [← Finset.sum_filter]
    have hcast : (2 : ℝ) ^ j ≤ (i : ℝ) := by exact_mod_cast hI'
    calc ∑ b ∈ W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)), (1 / (b : ℝ))
        ≤ 18 / (i : ℝ) := hd
      _ ≤ 18 / 2 ^ j := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcast
  have hc : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
  calc ∑ b ∈ W, (1 / (b : ℝ))
      ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), ∑ b ∈ W,
          (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := hsum
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (18 / 2 ^ j : ℝ) := Finset.sum_le_sum hblock
    _ = 18 := by
      rw [Finset.sum_const, Nat.card_Ico, hc, nsmul_eq_mul]
      push_cast
      field_simp

theorem blk_sum (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W) (j : ℕ) :
    ∑ b ∈ blk W j, (1 / (b : ℝ)) ≤ 18 := by
  have hsub : blk W j ⊆ W := Finset.filter_subset _ _
  have hco : (blk W j : Set ℕ).Pairwise Nat.Coprime :=
    Set.Pairwise.mono (Finset.coe_subset.mpr hsub) hadm.2.1
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hlo0 : lo 0 = 0 := by unfold lo; rw [if_pos rfl]
    have hhi0 : hi 0 = 4 := by unfold hi; norm_num
    have hI : blk W 0 ⊆ Icc 1 4 := by
      intro b hb
      unfold blk at hb
      obtain ⟨hbW, hb1, hb2⟩ := Finset.mem_filter.mp hb
      rw [hlo0] at hb1
      rw [hhi0] at hb2
      have hN := (hadm.2.2 b hbW).1
      exact Finset.mem_Icc.mpr ⟨by omega, hb2⟩
    have hcard : (blk W 0).card ≤ 4 := by
      have h := Finset.card_le_card hI
      rw [Nat.card_Icc] at h
      omega
    have hle1 : ∀ b ∈ blk W 0, 1 / (b : ℝ) ≤ 1 := by
      intro b hb
      have hbW := hsub hb
      have hN := (hadm.2.2 b hbW).1
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h := Finset.sum_le_card_nsmul (blk W 0) (fun b => 1 / (b : ℝ)) 1 hle1
    rw [nsmul_eq_mul, mul_one] at h
    have hc : ((blk W 0).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    linarith
  · have hlo : lo j = 2 ^ 2 ^ j := by unfold lo; rw [if_neg (by omega)]
    refine superdyadic_sum (blk W j) hco j (fun b hb => ?_)
    unfold blk at hb
    obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hb
    rw [hlo] at hb1
    exact ⟨hb1, hb2⟩

theorem blk_sub (W : Finset ℕ) (j : ℕ) : blk W j ⊆ W := by
  unfold blk
  exact Finset.filter_subset _ _

theorem blk_disj (W : Finset ℕ) (i j : ℕ) (hij : i ≠ j) : Disjoint (blk W i) (blk W j) := by
  have key : ∀ p q : ℕ, p < q → Disjoint (blk W p) (blk W q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro b hbp hbq
    unfold blk at hbp hbq
    have h1 := (Finset.mem_filter.mp hbp).2.2
    have h2 := (Finset.mem_filter.mp hbq).2.1
    have hq : q ≠ 0 := by omega
    have hlo : lo q = 2 ^ 2 ^ q := by unfold lo; rw [if_neg hq]
    have hle : hi p ≤ lo q := by
      rw [hlo]
      unfold hi
      have h3 : 2 ^ (p + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.pow_le_pow_right (by norm_num) h3
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem blk_cover_aux1 (b : ℕ) (hb : 1 ≤ b) (m : ℕ) :
    b ≤ 2 ^ 2 ^ (m + 1) → ∃ j, j < m + 1 ∧ lo j < b ∧ b ≤ hi j := by
  induction m with
  | zero =>
    intro hm
    refine ⟨0, by norm_num, ?_, hm⟩
    show (if (0 : ℕ) = 0 then 0 else 2 ^ 2 ^ 0) < b
    rw [if_pos rfl]
    omega
  | succ m ih =>
    intro hm
    by_cases h : b ≤ 2 ^ 2 ^ (m + 1)
    · obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, by omega, h1, h2⟩
    · refine ⟨m + 1, by omega, ?_, hm⟩
      unfold lo
      rw [if_neg (by omega)]
      omega
theorem blk_cover (W : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) (hW : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n) :
    ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j := by
  intro b hb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj, h1, h2⟩ := blk_cover_aux1 b (hW b hb).1 m (hW b hb).2
  exact ⟨j, hj, by unfold blk; exact Finset.mem_filter.mpr ⟨hb, h1, h2⟩⟩

theorem blk_card (W : Finset ℕ) (j : ℕ) : (blk W j).card ≤ hi j := by
  have hsub : blk W j ⊆ Ioc (lo j) (hi j) := by
    intro b hb
    unfold blk at hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_Ioc]
    exact hb.2
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at h1
  omega

theorem prod_blk (W : Finset ℕ) (n : ℕ) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j)
    (f : ℕ → ℝ) : ∏ j ∈ range n, ∏ b ∈ blk W j, f b = ∏ b ∈ W, f b := by
  have hU : (range n).biUnion (blk W) = W := by
    ext b
    constructor
    · intro hb
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
      exact blk_sub W j hj
    · intro hb
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hbj⟩
  have hdisj : ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint (blk W) :=
    fun i _ j _ hij => blk_disj W i j hij
  conv_rhs => rw [← hU]
  rw [Finset.prod_biUnion hdisj]

/- ## Block N: numerics -/

theorem pow_fact_le (s : ℝ) (hs : 0 ≤ s) (q0 q : ℕ) (h0 : 2 * s ≤ q0) (hq : q0 ≤ q) :
    s ^ q / (q.factorial : ℝ) ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h := Real.pow_div_factorial_le_exp s hs q0
    have e : Real.exp s * 2 ^ q0 / 2 ^ q0 = Real.exp s := by field_simp
    rw [e]
    exact h
  | succ q hq ih =>
    have hfac : s ^ (q + 1) / ((q + 1).factorial : ℝ) = s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1)) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hqR : (q0 : ℝ) ≤ q := by exact_mod_cast hq
    have hratio : s / ((q : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hnn : 0 ≤ s / ((q : ℝ) + 1) := by positivity
    have hE : 0 ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by positivity
    rw [hfac]
    calc s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1))
        ≤ (Real.exp s * 2 ^ q0 / 2 ^ q) * (1 / 2) := mul_le_mul ih hratio hnn hE
      _ = Real.exp s * 2 ^ q0 / 2 ^ (q + 1) := by
        rw [pow_succ]
        field_simp

theorem geom_tail (n : ℕ) : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) ≤ 1 / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : ∑ j ∈ range (n + 1), (1 / 4 : ℝ) ^ (n + 1 - j)
        = 1 / 4 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) + 1 / 4 := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · simp
    rw [key]
    linarith

theorem ratio_term (s G : ℝ) (hs : 0 ≤ s) (q0 a n j : ℕ) (h0 : 2 * s ≤ q0)
    (ha1 : q0 ≤ 2 * a + 1) (ha2 : Real.exp ((G + 2) * s) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s) ≤
      1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
  have hmm : mm a n j + 1 = 2 * a + 2 * (n - j) + 1 := by unfold mm; omega
  have hq : q0 ≤ mm a n j + 1 := by unfold mm; omega
  have h1 := pow_fact_le s hs q0 (mm a n j + 1) h0 hq
  have hE : Real.exp s * Real.exp ((G + 1) * s) = Real.exp ((G + 2) * s) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos : 0 ≤ Real.exp ((G + 1) * s) := (Real.exp_pos _).le
  have h4 : (4 : ℝ) ^ (n - j) = 2 ^ (2 * (n - j)) := by
    rw [pow_mul]
    norm_num
  have hpow : (2 : ℝ) ^ (mm a n j + 1) = 2 ^ (2 * a) * 2 * 4 ^ (n - j) := by
    rw [hmm, h4]
    ring
  calc s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s)
      ≤ (Real.exp s * 2 ^ q0 / 2 ^ (mm a n j + 1)) * Real.exp ((G + 1) * s) :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = (Real.exp s * Real.exp ((G + 1) * s)) * 2 ^ q0 / 2 ^ (mm a n j + 1) := by ring
    _ = Real.exp ((G + 2) * s) * 2 ^ q0 / 2 ^ (mm a n j + 1) := by rw [hE]
    _ ≤ 2 ^ (2 * a) / 2 ^ (mm a n j + 1) := by gcongr
    _ = 1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
      rw [hpow, one_div_pow]
      field_simp

theorem ratio_sum (s G : ℝ) (hs : 0 ≤ s) (q0 a n : ℕ) (h0 : 2 * s ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp ((G + 2) * s) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    ∑ j ∈ range n, s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s) ≤
      1 / 2 := by
  calc ∑ j ∈ range n, s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s)
      ≤ ∑ j ∈ range n, 1 / 2 * (1 / 4 : ℝ) ^ (n - j) :=
        Finset.sum_le_sum (fun j _ => ratio_term s G hs q0 a n j h0 ha1 ha2)
    _ = 1 / 2 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) := by rw [Finset.mul_sum]
    _ ≤ 1 / 2 * (1 / 3) := mul_le_mul_of_nonneg_left (geom_tail n) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

theorem exists_params (g : ℕ) :
    ∃ q0 a : ℕ, 2 * (18 * (g : ℝ)) ≤ q0 ∧ q0 ≤ 2 * a + 1 ∧
      Real.exp (((g : ℝ) + 2) * (18 * (g : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a) := by
  obtain ⟨a0, ha0⟩ := pow_unbounded_of_one_lt
    (Real.exp (((g : ℝ) + 2) * (18 * (g : ℝ))) * 2 ^ (36 * g)) (by norm_num : (1 : ℝ) < 4)
  refine ⟨36 * g, a0 + 36 * g, ?_, by omega, ?_⟩
  · push_cast
    linarith
  · have h4 : (4 : ℝ) ^ a0 ≤ 4 ^ (a0 + 36 * g) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (2 * (a0 + 36 * g)) = 4 ^ (a0 + 36 * g) := by
      rw [pow_mul]
      norm_num
    rw [e]
    linarith

theorem exists_n (y : ℕ) (hy : 2 ≤ y) : ∃ n : ℕ, 1 ≤ n ∧ y ≤ 2 ^ 2 ^ n ∧ 2 ^ 2 ^ n ≤ y ^ 2 := by
  classical
  have h1 : y ≤ 2 ^ y := (@Nat.lt_two_pow_self y).le
  have hex : ∃ n, y ≤ 2 ^ 2 ^ n := ⟨y, le_trans h1 (Nat.pow_le_pow_right (by norm_num) h1)⟩
  have hspec : y ≤ 2 ^ 2 ^ (Nat.find hex) := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0] at hspec
    norm_num at hspec
    have hy2 : y = 2 := by omega
    subst hy2
    exact ⟨1, le_refl _, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ y ≤ 2 ^ 2 ^ k := Nat.find_min hex (by omega)
    have hlt : 2 ^ 2 ^ k < y := not_le.mp hmin
    rw [hk] at hspec
    refine ⟨k + 1, by omega, hspec, ?_⟩
    have heq : 2 ^ 2 ^ (k + 1) = (2 ^ 2 ^ k) ^ 2 := by rw [← pow_mul, ← pow_succ]
    rw [heq]
    exact Nat.pow_le_pow_left hlt.le 2

theorem floor_facts (x D : ℕ) (hD : 2 ≤ D) (hx : 2 ^ D ≤ x) :
    2 ≤ ⌊(x : ℝ) ^ ((D : ℝ)⁻¹)⌋₊ ∧ ⌊(x : ℝ) ^ ((D : ℝ)⁻¹)⌋₊ ^ D ≤ x := by
  have hD0 : D ≠ 0 := by omega
  have hxr : (2 : ℝ) ^ D ≤ (x : ℝ) := by exact_mod_cast hx
  have hr0 : (0 : ℝ) ≤ (x : ℝ) ^ ((D : ℝ)⁻¹) := Real.rpow_nonneg (Nat.cast_nonneg x) _
  constructor
  · apply Nat.le_floor
    have h2 : ((2 : ℝ) ^ D) ^ ((D : ℝ)⁻¹) = 2 := Real.pow_rpow_inv_natCast (by positivity) hD0
    have h3 : ((2 : ℝ) ^ D) ^ ((D : ℝ)⁻¹) ≤ (x : ℝ) ^ ((D : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hxr (by positivity)
    rw [h2] at h3
    exact_mod_cast h3
  · have hle : ((⌊(x : ℝ) ^ ((D : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) ^ ((D : ℝ)⁻¹) :=
      Nat.floor_le hr0
    have hpow : ((⌊(x : ℝ) ^ ((D : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) ^ D ≤ (x : ℝ) := by
      calc ((⌊(x : ℝ) ^ ((D : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) ^ D ≤ ((x : ℝ) ^ ((D : ℝ)⁻¹)) ^ D :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hle D
        _ = (x : ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg x) hD0
    exact_mod_cast hpow

theorem prod_Ioc_choose (g y : ℕ) (hgy : g ≤ y) :
    (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) = 1 := by
  induction y, hgy using Nat.le_induction with
  | base => simp
  | succ y hgy ih =>
    have hyne : (y : ℝ) + 1 ≠ 0 := by positivity
    have hc : (y.choose g : ℝ) * ((y : ℝ) + 1) = ((y + 1).choose g : ℝ) * ((y : ℝ) + 1 - g) := by
      have h := Nat.choose_mul_succ_eq y g
      have h' : ((y.choose g * (y + 1) : ℕ) : ℝ) = (((y + 1).choose g * (y + 1 - g) : ℕ) : ℝ) := by
        rw [h]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : g ≤ y + 1)] at h'
      push_cast at h'
      linear_combination h'
    rw [Finset.prod_Ioc_succ_top hgy]
    have key : (1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ)) * ((y + 1).choose g : ℝ) = (y.choose g : ℝ) := by
      push_cast
      rw [one_sub_div hyne, div_mul_eq_mul_div, div_eq_iff hyne]
      linear_combination (-1 : ℝ) * hc
    calc (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ))
          * ((y + 1).choose g : ℝ)
        = (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) *
            ((1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ)) * ((y + 1).choose g : ℝ)) := by ring
      _ = 1 := by rw [key]; exact ih

theorem V_ge (g y : ℕ) (hy : 1 ≤ y) (W : Finset ℕ) (hW : ∀ b ∈ W, g < b ∧ b ≤ y) :
    1 ≤ (y : ℝ) ^ g * ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) := by
  by_cases hgy : g ≤ y
  · have hsub : W ⊆ Ioc g y := fun b hb => Finset.mem_Ioc.mpr (hW b hb)
    have hfac : ∀ b : ℕ, g < b → 0 ≤ 1 - (g : ℝ) / (b : ℝ) := by
      intro b hb
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hgb : (g : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.le
      have : (g : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbpos).mpr hgb
      linarith
    have hprod : ∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ)) ≤ ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) := by
      apply Finset.prod_le_prod_of_subset_of_le_one hsub
      · intro b hb
        exact hfac b (Finset.mem_Ioc.mp hb).1
      · intro b _ _
        have : (0 : ℝ) ≤ (g : ℝ) / (b : ℝ) := by positivity
        linarith
    have hPW0 : 0 ≤ ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) :=
      Finset.prod_nonneg fun b hb => hfac b (hW b hb).1
    have hC := prod_Ioc_choose g y hgy
    have hCle : ((y.choose g : ℕ) : ℝ) ≤ (y : ℝ) ^ g := by
      exact_mod_cast Nat.choose_le_pow y g
    have hC0 : (0 : ℝ) ≤ (y.choose g : ℝ) := Nat.cast_nonneg _
    have h1 : (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) ≤
        (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) :=
      mul_le_mul_of_nonneg_right hprod hC0
    have h2 : (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) ≤
        (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y : ℝ) ^ g :=
      mul_le_mul_of_nonneg_left hCle hPW0
    rw [hC] at h1
    linarith
  · have hempty : ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) = 1 := by
      apply Finset.prod_eq_one
      intro b hb
      exfalso
      have := hW b hb
      omega
    rw [hempty, mul_one]
    exact one_le_pow₀ (by exact_mod_cast hy)

theorem final_num (x y g E : ℕ) (V T : ℝ) (hx : 16 ≤ x) (hyD : y ^ (2 * (E + g)) ≤ x)
    (hV : 1 ≤ (y : ℝ) ^ g * V) (hT : 1 / 2 * x * V - (y : ℝ) ^ E ≤ T) :
    1 / 4 * x * V ≤ T := by
  have hyg : (0 : ℝ) ≤ (y : ℝ) ^ g := by positivity
  have hyE : (0 : ℝ) ≤ (y : ℝ) ^ E := by positivity
  have hV0 : 0 < V := by
    by_contra h
    have h' : V ≤ 0 := not_lt.mp h
    nlinarith
  have hyE' : (y : ℝ) ^ E ≤ (y : ℝ) ^ (E + g) * V := by
    have h1 : (y : ℝ) ^ E ≤ (y : ℝ) ^ E * ((y : ℝ) ^ g * V) := le_mul_of_one_le_right hyE hV
    calc (y : ℝ) ^ E ≤ (y : ℝ) ^ E * ((y : ℝ) ^ g * V) := h1
      _ = (y : ℝ) ^ (E + g) * V := by ring
  have hyD' : (y : ℝ) ^ (2 * (E + g)) ≤ (x : ℝ) := by exact_mod_cast hyD
  have hYY : (y : ℝ) ^ (E + g) * (y : ℝ) ^ (E + g) ≤ (x : ℝ) := by
    calc (y : ℝ) ^ (E + g) * (y : ℝ) ^ (E + g) = (y : ℝ) ^ (2 * (E + g)) := by ring
      _ ≤ (x : ℝ) := hyD'
  have hY0 : (0 : ℝ) ≤ (y : ℝ) ^ (E + g) := by positivity
  have hx16 : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h4 : 4 * (y : ℝ) ^ (E + g) ≤ (x : ℝ) := by
    rcases le_total ((y : ℝ) ^ (E + g)) 4 with h | h
    · linarith
    · nlinarith
  have h4V : 4 * ((y : ℝ) ^ (E + g) * V) ≤ (x : ℝ) * V := by
    have := mul_le_mul_of_nonneg_right h4 hV0.le
    linarith
  linarith

/- ## Block F: assembly -/

theorem eps_sum (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W) (n q0 a : ℕ)
    (h0 : 2 * (18 * (A.card : ℝ)) ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp (((A.card : ℝ) + 2) * (18 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    ∑ j ∈ range n, dens A.card (blk W j) (cE (mm a n j)) /
        ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) ≤ 1 / 2 := by
  refine le_trans (Finset.sum_le_sum fun j _ =>
    (block_eps A N M W hadm (blk W j) (blk_sub W j) (blk_sum A N M W hadm j) (mm a n j)).2) ?_
  exact ratio_sum (18 * (A.card : ℝ)) (A.card : ℝ) (by positivity) q0 a n h0 ha1 ha2

theorem main_part (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W) (n q0 a : ℕ)
    (hn : 1 ≤ n) (hWn : ∀ b ∈ W, b ≤ 2 ^ 2 ^ n)
    (h0 : 2 * (18 * (A.card : ℝ)) ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp (((A.card : ℝ) + 2) * (18 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    1 / 2 * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) ≤
      ∏ j ∈ range n, dens A.card (blk W j) (cU (mm a n j))
        - ∑ j ∈ range n, ∏ i ∈ range n,
            dens A.card (blk W i) (if i = j then cE (mm a n i) else cU (mm a n i)) := by
  have hn' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n := fun b hb =>
    ⟨by have := (hadm.2.2 b hb).1; omega, hWn b hb⟩
  have hcov := blk_cover W n hn hn'
  have hWeq : ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) =
      ∏ j ∈ range n, ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) :=
    (prod_blk W n hcov _).symm
  have hV : ∀ j, 0 < ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) := fun j =>
    (block_V A N M W hadm (blk W j) (blk_sub W j) (mm a n j) (mm_even a n j)).1
  have hsg : ∀ j, ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) ≤
      dens A.card (blk W j) (cU (mm a n j)) := fun j =>
    (block_V A N M W hadm (blk W j) (blk_sub W j) (mm a n j) (mm_even a n j)).2
  have hε : ∀ j, 0 ≤ dens A.card (blk W j) (cE (mm a n j)) := fun j =>
    (block_eps A N M W hadm (blk W j) (blk_sub W j) (blk_sum A N M W hadm j) (mm a n j)).1
  have hmt := main_term n (fun j => dens A.card (blk W j) (cU (mm a n j)))
    (fun j => ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)))
    (fun j => dens A.card (blk W j) (cE (mm a n j))) hV hsg hε
    (eps_sum A N M W hadm n q0 a h0 ha1 ha2)
  have hkey : ∀ j, ∏ i ∈ range n, dens A.card (blk W i) (if i = j then cE (mm a n i) else cU (mm a n i))
      = ∏ i ∈ range n, (if i = j then dens A.card (blk W i) (cE (mm a n i))
          else dens A.card (blk W i) (cU (mm a n i))) := by
    intro j
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hWeq, Finset.sum_congr rfl fun j _ => hkey j]
  exact hmt

theorem rem_part (A : Finset ℕ) (W : Finset ℕ) (y n a : ℕ) (hny : 2 ^ 2 ^ n ≤ y ^ 2) :
    ∏ j ∈ range n, mass A.card (blk W j) (cU (mm a n j))
        + ∑ j ∈ range n, ∏ i ∈ range n,
            mass A.card (blk W i) (if i = j then cE (mm a n i) else cU (mm a n i)) ≤
      (y : ℝ) ^ (4 * (A.card + 1) * (2 * a + 5)) := by
  have hg : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hkey : ∀ j, ∏ i ∈ range n, mass A.card (blk W i)
      (if i = j then cE (mm a n i) else cU (mm a n i)) =
      ∏ i ∈ range n, (if i = j then mass A.card (blk W i) (cE (mm a n i))
          else mass A.card (blk W i) (cU (mm a n i))) := by
    intro j
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  simp only [hkey]
  have hP := prod_add_ge n (fun j => mass A.card (blk W j) (cU (mm a n j)))
    (fun j => mass A.card (blk W j) (cE (mm a n j)))
    (fun j => mass_nonneg _ hg _ _) (fun j => mass_nonneg _ hg _ _)
  refine le_trans hP ?_
  have h1 : ∏ j ∈ range n, (mass A.card (blk W j) (cU (mm a n j)) + mass A.card (blk W j) (cE (mm a n j)))
      ≤ ∏ j ∈ range n, (1 + (A.card : ℝ) * ((blk W j).card : ℝ)) ^ (mm a n j + 1) := by
    apply Finset.prod_le_prod
    · intro j _
      exact add_nonneg (mass_nonneg _ hg _ _) (mass_nonneg _ hg _ _)
    · intro j _
      exact mass_le _ hg _ _
  have h2 := rem_bound A.card a n (blk W) (fun j => blk_card W j)
  have h3 : ((2 : ℝ) ^ 2 ^ n) ^ (2 * (A.card + 1) * (2 * a + 5)) ≤
      (y : ℝ) ^ (4 * (A.card + 1) * (2 * a + 5)) := by
    have hny' : (2 : ℝ) ^ 2 ^ n ≤ (y : ℝ) ^ 2 := by exact_mod_cast hny
    calc ((2 : ℝ) ^ 2 ^ n) ^ (2 * (A.card + 1) * (2 * a + 5))
        ≤ ((y : ℝ) ^ 2) ^ (2 * (A.card + 1) * (2 * a + 5)) :=
          pow_le_pow_left₀ (by positivity) hny' _
      _ = (y : ℝ) ^ (4 * (A.card + 1) * (2 * a + 5)) := by
          rw [← pow_mul]
          congr 1
          ring
  exact le_trans h1 (le_trans h2 h3)

theorem core (A : Finset ℕ) (N : ℕ) (M : Exclusions) (W : Finset ℕ) (hadm : Adm A N M W) (y n q0 a : ℕ)
    (hWy : ∀ b ∈ W, b ≤ y) (hn : 1 ≤ n) (hyn : y ≤ 2 ^ 2 ^ n) (hny : 2 ^ 2 ^ n ≤ y ^ 2)
    (h0 : 2 * (18 * (A.card : ℝ)) ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp (((A.card : ℝ) + 2) * (18 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a))
    (x : ℕ) :
    1 / 2 * x * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ))
        - (y : ℝ) ^ (4 * (A.card + 1) * (2 * a + 5)) ≤
      ((sift A M W x).card : ℝ) := by
  have hn' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n := fun b hb =>
    ⟨by have := (hadm.2.2 b hb).1; omega, le_trans (hWy b hb) hyn⟩
  have hcov := blk_cover W n hn hn'
  have hS := sieve_lower A N M W hadm (blk W) n (blk_sub W) (blk_disj W) hcov
    (fun j => mm a n j) (fun j => mm_even a n j) x
  have hMP := main_part A N M W hadm n q0 a hn (fun b hb => le_trans (hWy b hb) hyn) h0 ha1 ha2
  have hR := rem_part A W y n a hny
  have hx : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hxM := mul_le_mul_of_nonneg_left hMP hx
  linarith

end UniformBrun

-- The elementary Mertens second theorem below is adapted from @MBimrose,
-- oeis-a082512.R1.H2, which credits BalancedPrimes.balanced_primes.R1.H2, PR #2471.
section BPLib

/-!
Mertens' theorems.

Elementary proofs, over the reals, of the three theorems of Mertens (1874):

* `OMALib.Mertens.abs_sum_log_div_sub_log_le` (first theorem):
  `|∑_{p ≤ x} log p / p - log x| ≤ mertens1Const + log 2` for `x ≥ 1`;
* `OMALib.Mertens.abs_sum_inv_sub_log_log_le` (second theorem):
  `|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const` for `x ≥ 2`;
* `OMALib.Mertens.prod_one_sub_inv_bounds` (third theorem, product form):
  `exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp mertens2Const / log z` for `z ≥ 2`;

with existential forms `mertens1`, `mertens2`, `mertens3`. Sums over primes `p ≤ x` are written
`∑ p ∈ Nat.primesLE ⌊x⌋₊`, as in `Mathlib.NumberTheory.Chebyshev`.

The first theorem follows from Legendre's formula for `log N!`, the bounds
`N log N - N ≤ log N! ≤ N log N` and Chebyshev's bound `θ(N) ≤ N log 4`. The second follows
from the first by discrete partial summation, run as an induction on `N`. The third follows from
the second and `-t / (1 - t) ≤ log (1 - t) ≤ -t`.
-/

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨mertens1Const + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := mertens2NatConst + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' second theorem**, existential form. -/
theorem mertens2 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C :=
  ⟨mertens2Const, abs_sum_inv_sub_log_log_le⟩

end OMALib.Mertens
end BPLib

namespace UniformTuple
open Finset Real OMA.S_mo_163405
noncomputable section

lemma spatial {y z : ℕ} (hy : 1 ≤ y) (hz : y ≤ z) :
    ∑ p ∈ Ioc y z, 1/((p:ℝ)*(p-1)) ≤ 1/(y:ℝ) := by
  let f := fun i : ℕ => 1/((i:ℝ)-1)
  have e (p : ℕ) (u : p ∈ Ioc y z) : 1/((p:ℝ)*(p-1)) = f p - f (p+1) := by
    have q : (1:ℝ) < p := by exact_mod_cast lt_of_le_of_lt hy (mem_Ioc.mp u).1
    unfold f
    push_cast
    rw [add_sub_cancel_right]
    have : 0 < (p:ℝ) - 1 := by linarith
    field_simp
    ring
  rw [sum_congr rfl e,show Ioc y z = Ico (y+1) (z+1) by ext;simp]
  have v := sum_Ico_sub f (Nat.succ_le_succ hz)
  rw [sum_sub_distrib] at v ⊢
  have t (x : ℕ) : f (x+1)=1/(x:ℝ) := by simp [f]
  rw [t,t] at v
  linarith [show 0 ≤ 1/(z:ℝ) by positivity]

lemma single {k p : ℕ} (h : 0 < k) (u : k < p) :
    -(k:ℝ)*(1/(p:ℝ)) - (k:ℝ)^3*(1/((p:ℝ)*(p-1))) ≤ log (1-(k:ℝ)/p) := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast h
  have b : (k:ℝ)+1 ≤ p := by exact_mod_cast u
  have c : 0 < (p:ℝ) := by linarith
  have d : 0 < (p:ℝ)-k := by linarith
  have e : 0 < (p:ℝ)-1 := by linarith
  have t : 0 < 1-(k:ℝ)/p := sub_pos.mpr ((div_lt_one c).mpr (by linarith))
  have m : (p:ℝ)-1 ≤ k*(p-k:ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  refine le_trans ?_ (one_sub_inv_le_log_of_pos t)
  rw [show 1-(k:ℝ)/p=((p:ℝ)-k)/p by field_simp,inv_div]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left m (sq_nonneg (k:ℝ))]

lemma density (k : ℕ) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℕ, 2 ≤ y → k ≤ y →
      c/(log (y:ℝ))^k ≤ V k y := by
  let C := OMALib.Mertens.mertens2NatConst
  refine ⟨exp (-(k:ℝ)*C-(k:ℝ)^3),exp_pos _,?_⟩
  intro y hy ky
  let W := (Ioc k y).filter Nat.Prime
  have pp (p : ℕ) (hp : p ∈ W) : 0 < 1 - (k:ℝ)/p := by
    have u := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact sub_pos.mpr ((div_lt_one (by exact_mod_cast (show 0 < p by omega))).mpr (by exact_mod_cast u))
  have logp : 0 < log (y:ℝ) := log_pos (by exact_mod_cast hy)
  have q : W ⊆ Nat.primesLE y := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp a).2,b⟩
  have sm : ∑ p ∈ W, 1/(p:ℝ) ≤ log (log y)+C := by
    refine (sum_le_sum_of_subset_of_nonneg q (fun _ _ _ => by positivity)).trans ?_
    have v := (abs_le.mp (OMALib.Mertens.abs_sum_inv_sub_log_log_le_nat y hy)).2
    unfold C
    linarith
  have st : ∑ p ∈ W, 1/((p:ℝ)*(p-1)) ≤ 1 := by
    have r := spatial hk ky
    refine (sum_le_sum_of_subset_of_nonneg (show W ⊆ Ioc k y from filter_subset _ _) ?_).trans
      (r.trans (one_div_le_one_div_of_le zero_lt_one (show (1:ℝ) ≤ k by exact_mod_cast hk) |>.trans_eq (by norm_num)))
    intro p hp _
    have l : (1:ℝ) < p := by exact_mod_cast lt_of_le_of_lt hk (mem_Ioc.mp hp).1
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
  have v := sum_le_sum (s:=W) (fun p hp => single hk (mem_Ioc.mp (mem_filter.mp hp).1).1)
  rw [sum_sub_distrib,←mul_sum,←mul_sum] at v
  apply (log_le_log_iff (by positivity) (prod_pos pp)).mp
  rw [Real.log_div (by positivity) (by positivity),log_exp,log_pow,log_prod (fun i hi => (pp i hi).ne')]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left st (show 0 ≤ (k:ℝ)^3 by positivity)]) v

end
end UniformTuple

namespace UniformTuple
open Finset Real OMA.S_mo_163405 UniformBrun
noncomputable section
variable {k y X U R : ℕ} {A B : Fin k → ℕ}

def roots (A B : Fin k → ℕ) (i : Fin k) (p : ℕ) :=
  (range p).filter fun t => p ∣ val A B i t

lemma one_root (i : Fin k) (p : ℕ) (co : Nat.Coprime p (A i)) :
    (roots A B i p).card ≤ 1 := by
  rw [card_le_one]
  intro t ht u hu
  obtain ⟨a,b⟩ := mem_filter.mp ht
  obtain ⟨c,d⟩ := mem_filter.mp hu
  have e : A i*t+B i ≡ A i*u+B i [MOD p] := by
    change (A i*t+B i)%p = (A i*u+B i)%p
    exact (Nat.dvd_iff_mod_eq_zero.mp b).trans (Nat.dvd_iff_mod_eq_zero.mp d).symm
  exact (Nat.ModEq.cancel_left_of_coprime co.gcd_eq_one (Nat.ModEq.add_right_cancel' _ e)).eq_of_lt_of_lt
    (mem_range.mp a) (mem_range.mp c)

lemma atmost (i : Fin k) (p : ℕ) (hp : p.Prime) (gt : k < p)
    (ad : admissible A B X y U R) : (roots A B i p).card ≤ 1 := by
  by_cases t : p ∣ A i
  · apply card_le_one.mpr
    intro a ha b _
    have v := (mem_filter.mp ha).2
    have h : p ∣ B i := (Nat.dvd_add_right (dvd_mul_of_dvd_left t a)).mp v
    exact (ad.2.2.2.2.1 p hp gt i t h).elim
  exact one_root _ _ (hp.coprime_iff_not_dvd.mpr t)

lemma pad (hk : 0 < k) (ad : admissible A B X y U R) :
    ∃ M : Exclusions, Adm (Icc 1 k) k M ((Ioc k y).filter Nat.Prime) ∧
    ∀ t ∈ sift (Icc 1 k) M ((Ioc k y).filter Nat.Prime) X,
      ∀ i p, Nat.Prime p → p ≤ y → ¬p ∣ val A B i t := by

  let W := (Ioc k y).filter Nat.Prime
  let F (p : ℕ) := univ.biUnion fun i => roots A B i p
  have q (p : ℕ) (hp : p ∈ W) : ∃ T : Finset ℕ, F p ⊆ T ∧ T ⊆ range p ∧ T.card = k := by
    obtain ⟨v,u⟩ := mem_filter.mp hp
    have kp := (mem_Ioc.mp v).1
    apply exists_subsuperset_card_eq
    · intro r hr
      obtain ⟨i,_,w⟩ := mem_biUnion.mp hr
      exact (mem_filter.mp w).1
    · simpa only [card_univ,Fintype.card_fin,mul_one] using
        card_biUnion_le_card_mul univ (fun i => roots A B i p) 1 (fun i _ => atmost i p u kp ad)
    rw [card_range]
    exact kp.le
  choose! M cover sub count using q
  refine ⟨M,⟨Subset.rfl,?_,?_⟩,?_⟩
  · intro p hp q hq ne
    exact (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr ne
  · intro p hp
    have eq (I : Finset ℕ) (hi : 1 ∈ I) : ((range p).filter (fun r => ∃ a ∈ I, Hit p a M r)) = M p := by
      ext r
      rw [mem_filter]
      constructor
      · rintro ⟨hr,a,_,e⟩
        simpa [Hit,Nat.mod_eq_of_lt (mem_range.mp hr)] using e
      intro w
      have l := sub p hp w
      exact ⟨l,1,hi,by simpa [Hit,Nat.mod_eq_of_lt (mem_range.mp l)] using w⟩
    exact ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1,by rw [eq _ (mem_Icc.mpr ⟨le_rfl,hk⟩),count p hp,Nat.card_Icc];omega⟩
  intro t ht i p hp py u
  by_cases h : p ≤ k
  · exact ad.2.2.2.1 p hp h i t u
  have pw : p ∈ W := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge h,py⟩,hp⟩
  apply (mem_filter.mp ht).2 p pw 1 (mem_Icc.mpr ⟨le_rfl,hk⟩)
  apply cover p pw
  have c := ((Nat.mod_modEq t p).mul_left (A i)).add_right (B i)
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),
    (c.dvd_iff dvd_rfl).mpr u⟩⟩

lemma power_aux (k : ℕ) :
    exp (((k:ℝ)+2)*(18*k)) * 2^(36*k) ≤ 2^(2*(50*(k+1)^2)) := by
  have x : exp (1:ℝ) ≤ 4 := by linarith [Real.exp_one_lt_d9]
  let n := (k+2)*(18*k)
  have p : ((k:ℝ)+2)*(18*k) = (n:ℝ)*1 := by unfold n;push_cast;ring
  rw [p,Real.exp_nat_mul]
  calc
    _ ≤ (4:ℝ)^n * 2^(36*k) := by gcongr
    _ = 2^(2*n+36*k) := by rw [pow_add,pow_mul (2:ℝ) 2 n];norm_num
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      unfold n
      nlinarith

lemma rough (hk : 0 < k) (hy : 2 ≤ y) (ad : admissible A B X y U R) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 X ∧ (∀ t ∈ S, ∀ i p, Nat.Prime p → p ≤ y → ¬p ∣ val A B i t) ∧
      (X:ℝ)/2*V k y - (y:ℝ)^E k ≤ S.card := by
  obtain ⟨M,h,q⟩ := pad hk ad
  refine ⟨_,filter_subset _ _,q,?_⟩
  obtain ⟨n,hn,lo,hi⟩ := exists_n y hy
  have c : (Icc 1 k).card = k := by rw [Nat.card_Icc];omega
  have v := core (Icc 1 k) k M _ h y n (36*k) (50*(k+1)^2)
    (fun _ hb => (mem_Ioc.mp (mem_filter.mp hb).1).2) hn lo hi
    (by rw [c];push_cast;linarith) (by nlinarith) (by rw [c];exact power_aux k) X
  rw [c] at v
  rw [div_eq_mul_one_div,mul_comm (X:ℝ)]
  exact v
end
end UniformTuple

namespace UniformTuple
open Finset Real OMA.S_mo_163405 UniformBrun
noncomputable section
variable {k y X U R : ℕ} {A B : Fin k → ℕ}

def badSquare (A B : Fin k → ℕ) (X : ℕ) (i : Fin k) (p : ℕ) :=
  (Icc 1 X).filter fun t => p*p ∣ val A B i t

lemma bad_bound (i : Fin k) (p : ℕ) (hp : p.Prime) (gt : y < p)
    (ad : admissible A B X y U R) :
    ((badSquare A B X i p).card:ℝ) ≤ X * (1/((p:ℝ)*(p-1))) + 1 := by
  let q := p*p
  have qp : 0 < q := Nat.mul_pos hp.pos hp.pos
  have co : Nat.Coprime p (A i) := hp.coprime_iff_not_dvd.mpr (fun hd =>
    gt.not_ge ((Nat.le_of_dvd (ad.1 i).1 hd).trans (ad.1 i).2))
  have t := one_root (B:=B) i q (show Nat.Coprime (p*p) (A i) from by simpa only [sq] using co.pow_left 2)
  have per (j : ℕ) : q ∣ val A B i (j+q) ↔ q ∣ val A B i j := by
    rw [OMA.S_mo_163405.val,OMA.S_mo_163405.val,mul_add,add_right_comm,←Nat.dvd_add_iff_left (dvd_mul_left q (A i))]
  have e : ((badSquare A B X i p).card:ℝ) -
      X*(((roots A B i q).card:ℝ)/q) ≤ (roots A B i q).card :=
    (abs_le.mp (periodic_count (fun j => q ∣ val A B i j) q qp per X)).2
  have a : ((roots A B i q).card:ℝ) ≤ 1 := by exact_mod_cast t
  have g : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have d : ((roots A B i q).card:ℝ)/q ≤ 1/((p:ℝ)*(p-1)) := by
    apply div_le_div₀ zero_le_one a (mul_pos (by positivity) (by linarith))
    unfold q
    rw [Nat.cast_mul]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) X)]

def lost (A B : Fin k → ℕ) (X y U : ℕ) : Finset ℕ :=
  univ.biUnion fun i => ((Ioc y U).filter Nat.Prime).biUnion (badSquare A B X i)

lemma lost_bound (hy : 2 ≤ y) (hu : y ≤ U) (ad : admissible A B X y U R) :
    ((lost A B X y U).card : ℝ) ≤ k*((X:ℝ)/y+U) := by
  let W := (Ioc y U).filter Nat.Prime
  have small : W ⊆ Ioc y U := filter_subset _ _
  have size : W.card ≤ U := (card_le_card small).trans (by rw [Nat.card_Ioc];omega)
  have z : ∑ p ∈ W, 1/((p:ℝ)*(p-1)) ≤ 1/(y:ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg small ?_).trans (spatial (by omega) hu)
    intro p hp _
    have lp : (1:ℝ)<p := by exact_mod_cast (show 1 < p from lt_of_le_of_lt (by omega) (mem_Ioc.mp hp).1)
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
  have each (i : Fin k) : ((W.biUnion (badSquare A B X i)).card : ℝ) ≤ (X:ℝ)/y+U := by
    have a := (card_biUnion_le (s:=W) (t:=badSquare A B X i))
    refine le_trans (b:=∑ p ∈ W, ((badSquare A B X i p).card:ℝ)) (by exact_mod_cast a) ?_
    apply le_trans (sum_le_sum fun p hp =>
      bad_bound i p (mem_filter.mp hp).2 (mem_Ioc.mp (small hp)).1 ad)
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,div_eq_mul_one_div (X:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left z (by positivity)) (by exact_mod_cast size)
  have h := card_biUnion_le (s:=univ) (t:=fun i => W.biUnion (badSquare A B X i))
  unfold lost
  refine le_trans (b:=∑ i, ((W.biUnion (badSquare A B X i)).card:ℝ)) (by exact_mod_cast h) ?_
  exact (sum_le_sum (s:=univ) (fun i _ => each i)).trans_eq (by simp [mul_add])

end
end UniformTuple

namespace UniformTuple
open Finset Real OMA.S_mo_163405
noncomputable section
variable {k y X U R : ℕ} {A B : Fin k → ℕ}

lemma cross (ad : admissible A B X y U R) {t : ℕ}
    (rough : ∀ i p, Nat.Prime p → p ≤ y → ¬ p ∣ val A B i t)
    (i j : Fin k) (ne : i ≠ j) : Nat.Coprime (val A B i t) (val A B j t) := by
  apply Nat.coprime_of_dvd
  intro p prime u v
  have gt : y < p := lt_of_not_ge (fun h => rough i p prime h u)
  have a : p ∣ (A i*A j*t) + A i*B j := by
    rw [mul_assoc,←mul_add]
    exact dvd_mul_of_dvd_right v _
  have b : p ∣ (A i*A j*t) + A j*B i := by
    rw [mul_comm (A i) (A j),mul_assoc,←mul_add]
    exact dvd_mul_of_dvd_right u _
  have e : A i*A j*t+A i*B j ≡ A i*A j*t+A j*B i [MOD p] :=
    (Nat.dvd_iff_mod_eq_zero.mp a).trans (Nat.dvd_iff_mod_eq_zero.mp b).symm
  exact ad.2.2.1 i j ne ((Nat.ModEq.add_left_cancel' _ e).eq_of_lt_of_lt
    ((ad.2.1 i j).trans_lt gt) ((ad.2.1 j i).trans_lt gt))

lemma keep (hy : 2 ≤ y) (ad : admissible A B X y U R)
    {t : ℕ} (ht : t ∈ Icc 1 X)
    (rough : ∀ i p, Nat.Prime p → p ≤ y → ¬ p ∣ val A B i t)
    (h : t ∉ lost A B X y U) : t ∈ good A B X R := by
  have tp := (mem_Icc.mp ht).1
  have nz (i : Fin k) : 0 < val A B i t :=
    Nat.add_pos_left (Nat.mul_pos (ad.1 i).1 tp) _
  have m (i : Fin k) : val A B i t ≤ val A B i X :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (mem_Icc.mp ht).2) _
  have sqf (i : Fin k) : Squarefree (val A B i t) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    have lo : y < p := lt_of_not_ge (fun b => rough i p hp b (dvd_of_mul_right_dvd hd))
    have hi : p ≤ U := by
      have s := (Nat.le_of_dvd (nz i) hd).trans ((m i).trans (ad.2.2.2.2.2 i).1)
      nlinarith
    exact h (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,hp⟩,mem_filter.mpr ⟨ht,hd⟩⟩⟩)
  have all (F : Finset (Fin k)) : Squarefree (∏ i ∈ F, val A B i t) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F ni ih =>
      rw [prod_insert ni,Nat.squarefree_mul_iff]
      refine ⟨Nat.coprime_prod_right_iff.mpr ?_,sqf i,ih⟩
      intro j hj
      exact cross ad rough _ _ (fun e => ni (e.symm ▸ hj))
  refine mem_filter.mpr ⟨ht,all _,?_⟩
  intro i
  let P := (val A B i t).primeFactors
  have u : ∀ p ∈ P, y ≤ p := by
    intro p hp
    obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hp
    exact le_of_not_gt fun e => rough i p a e.le b
  have w : y^P.card ≤ y^R := by
    calc
      _ = ∏ _p ∈ P, y := (prod_const _).symm
      _ ≤ ∏ p ∈ P, p := prod_le_prod' u
      _ ≤ val A B i t := Nat.le_of_dvd (nz i) (Nat.prod_primeFactors_dvd _)
      _ ≤ _ := (m i).trans (ad.2.2.2.2.2 i).2
  exact (pow_le_pow_iff_right₀ (by omega : 1 < y)).mp w
end
end UniformTuple

open OMA.S_mo_163405 UniformTuple Finset
theorem UniformTuple.finiteBound : ∀ k : ℕ, 0 < k → ∃ c : ℝ, 0 < c ∧
      ∀ y : ℕ, 2 ≤ y → k ≤ y →
        c / (Real.log (y:ℝ))^k ≤ V k y ∧
        ∀ (A B : Fin k → ℕ) (X U R : ℕ), y ≤ U → admissible A B X y U R →
          (X:ℝ)/2 * V k y - (y:ℝ)^(E k) - k*((X:ℝ)/y + U) ≤
            ((good A B X R).card:ℝ) := by
  intro k hk
  obtain ⟨c,hc,d⟩ := density k hk
  refine ⟨c,hc,fun y hy ky => ⟨d y hy ky,?_⟩⟩
  intro A B X U R hu ad
  obtain ⟨S,s,r,v⟩ := rough hk hy ad
  have u : S ⊆ good A B X R ∪ lost A B X y U := by
    intro t ht
    by_cases h : t ∈ lost A B X y U
    · exact mem_union_right _ h
    exact mem_union_left _ (keep hy ad (s ht) (r t ht) h)
  have z : (S.card:ℝ) ≤ (good A B X R).card + ((lost A B X y U).card:ℝ) :=
    by exact_mod_cast (card_le_card u).trans (card_union_le _ _)
  linarith [lost_bound hy hu ad]

namespace MoveSieve
open OMA.S_mo_163405 Finset Real
noncomputable section

def small (k : ℕ) := (Icc 1 k).filter Nat.Prime
def period (k : ℕ) := ∏ p ∈ small k, p

lemma period_pos (k : ℕ) : 0 < period k :=
  Finset.prod_pos fun _ hp => (mem_filter.mp hp).2.pos

lemma small_mem {p k : ℕ} (hp : p.Prime) (hpk : p ≤ k) : p ∈ small k :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpk⟩,hp⟩

lemma large_avoid {p k : ℕ} (hp : p.Prime) (hpk : k < p) : ¬ p ∣ period k := by
  intro d
  obtain ⟨q,hq,t⟩ := (hp.prime.dvd_finsetProd_iff id).mp (show p ∣ ∏ q ∈ small k, id q from d)
  have e : p=q := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hq).2).mp t
  exact hpk.not_ge (e.le.trans (mem_Icc.mp (mem_filter.mp hq).1).2)

variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

lemma progression (M : ℕ) (hl : localCondition a b) :
    ∃ r : ℕ, M ≤ r ∧ r ≤ period k * (M+1) ∧
      ∀ p : ℕ, p.Prime → p ≤ k → ∀ i t, ¬ (p : ℤ) ∣ form a b i (period k*t+r) := by
  classical
  have witness (p : ℕ) : ∃ w : ℕ, p.Prime → ∀ i, ¬ (p:ℤ) ∣ form a b i w := by
    by_cases hp : p.Prime
    · obtain ⟨w,h⟩ := hl p hp
      exact ⟨w,fun _ => h⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose w hw using witness
  have nz : ∀ p ∈ small k, p ≠ 0 := fun _ hp => (mem_filter.mp hp).2.ne_zero
  have pair : Set.Pairwise (↑(small k) : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq ne => (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr ne
  let u := Nat.chineseRemainderOfFinset w id (small k) nz pair
  have hu : (u:ℕ) < period k := Nat.chineseRemainderOfFinset_lt_prod w id nz pair
  have pl := period_pos k
  refine ⟨period k*M+u, (Nat.le_mul_of_pos_left M pl).trans (Nat.le_add_right _ _),?_,?_⟩
  · rw [mul_add,mul_one]
    omega
  intro p hp hpk i t d
  have pm := small_mem hp hpk
  have dp : p ∣ period k := dvd_prod_of_mem id pm
  have he : period k*t+(period k*M+u.val) ≡ w p [MOD p] := by
    rw [← add_assoc, ← mul_add]
    have h : period k * (t+M) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dp _)
    simpa only [zero_add] using h.add (show u.val ≡ w p [MOD p] from u.property p pm)
  exact hw p hp i (((Int.natCast_modEq_iff.mpr he).mul_left (a i) |>.add_right (b i)).dvd_iff.mp d)

lemma primitive (r p : ℕ) (hp : p.Prime) (hpk : k < p) (i : Fin k)
    (hl : localCondition a b) (hd : p ∣ a i * period k) : ¬ (p : ℤ) ∣ form a b i r := by
  have ha : (p : ℤ) ∣ (a i : ℤ) := Int.natCast_dvd_natCast.mpr
    ((hp.dvd_mul.mp hd).resolve_right (large_avoid hp hpk))
  obtain ⟨t,ht⟩ := hl p hp
  intro d
  have db : (p : ℤ) ∣ b i := by
    simpa [form] using dvd_sub d (dvd_mul_of_dvd_left ha (r : ℤ))
  exact ht i (dvd_add (dvd_mul_of_dvd_left ha _) db)

end
end MoveSieve

namespace MoveSieve
open OMA.S_mo_163405 Finset Real
noncomputable section
variable {k M y r : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

def slope (a : Fin k → ℕ) (i : Fin k) := a i * period k
def shift (a : Fin k → ℕ) (b : Fin k → ℤ) (r : ℕ) (i : Fin k) :=
  (form a b i r).toNat

lemma back (h : ∀ i, 0 < a i ∧ a i ≤ M ∧ (b i).natAbs ≤ M)
    (hr : M ≤ r) (i : Fin k) : (shift a b r i : ℤ) = form a b i r := by
  unfold shift
  apply Int.toNat_of_nonneg
  have z : M ≤ a i*r := hr.trans (Nat.le_mul_of_pos_left _ (h i).1)
  have u : (M:ℤ) ≤ (a i:ℤ)*r := by exact_mod_cast z
  have v := (h i).2.2
  unfold form
  omega

lemma mapped (h : ∀ i, 0 < a i ∧ a i ≤ M ∧ (b i).natAbs ≤ M)
    (hr : M ≤ r) (i : Fin k) (t : ℕ) :
    (val (slope a) (shift a b r) i t : ℤ) = form a b i (period k*t+r) := by
  unfold OMA.S_mo_163405.val slope
  push_cast
  rw [back h hr]
  unfold form
  push_cast
  ring

lemma upper (h : ∀ i, 0 < a i ∧ a i ≤ M ∧ (b i).natAbs ≤ M)
    (hr : M ≤ r) (hu : r ≤ period k*(M+1)) (i : Fin k) :
    shift a b r i ≤ M*(period k*(M+1))+M := by
  have t := (h i).2.2
  have w : (b i) ≤ (M:ℤ) := by omega
  have z := Nat.mul_le_mul (h i).2.1 hu
  rw [← Nat.cast_le (α := ℤ), back h hr]
  unfold form
  push_cast
  exact add_le_add (by exact_mod_cast z) w

lemma validBlock (h : ∀ i, 0 < a i ∧ a i ≤ M ∧ (b i).natAbs ≤ M)
    (cross : ∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i)
    (hl : localCondition a b)
    (hr : M ≤ r) (hu : r ≤ period k*(M+1))
    (avoid : ∀ p : ℕ, p.Prime → p ≤ k → ∀ i t, ¬ (p : ℤ) ∣ form a b i (period k*t+r))
    (hy : 2 ≤ y) (hc : (period k+1)^2 * (M+1)^3 ≤ y) :
    admissible (slope a) (shift a b r) (y^(E k+4)) y (y^(E k+3)) (E k+5) := by
  have hsum : M*period k + (M*(period k*(M+1))+M) ≤ y := by
    apply le_trans _ hc
    ring_nf
    omega
  have hp := period_pos k
  have hi (i : Fin k) : slope a i ≤ M * period k := Nat.mul_le_mul_right _ (h i).2.1
  refine ⟨fun i => ⟨Nat.mul_pos (h i).1 hp, (hi i).trans (by omega)⟩,?_,?_,?_,?_,?_⟩
  · intro i j
    refine (Nat.mul_le_mul (hi i) (upper h hr hu j)).trans (le_trans ?_ hc)
    ring_nf
    omega
  · intro i j hij eq
    have e : ((slope a i:ℤ) * shift a b r j) = (slope a j:ℤ) * shift a b r i :=
      by exact_mod_cast eq
    rw [back h hr,back h hr] at e
    unfold form slope at e
    push_cast at e
    exact cross i j hij (mul_left_cancel₀ (show (period k:ℤ) ≠ 0 by positivity)
      (by linear_combination e))
  · intro p hpr hk i t d
    apply avoid p hpr hk i t
    rw [← mapped h hr i t]
    exact Int.natCast_dvd_natCast.mpr d
  · intro p hpr hk i d e
    apply primitive r p hpr hk i hl d
    rw [← back h hr]
    exact Int.natCast_dvd_natCast.mpr e
  · intro i
    have one : 1 ≤ y^(E k+4) := Nat.one_le_pow _ _ (by omega)
    have size : val (slope a) (shift a b r) i (y^(E k+4)) ≤ y^(E k+5) := by
      calc
        _ ≤ (slope a i + shift a b r i) * y^(E k+4) := by
          unfold OMA.S_mo_163405.val
          rw [add_mul]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ one) _
        _ ≤ y * y^(E k+4) := Nat.mul_le_mul_right _ ((Nat.add_le_add (hi i) (upper h hr hu i)).trans hsum)
        _ = _ := (pow_succ' y (E k+4)).symm
    exact ⟨size.trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)),size⟩

lemma transfer {x X R : ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ M ∧ (b i).natAbs ≤ M)
    (hr : M ≤ r) (le : period k*X + r ≤ x) :
    (good (slope a) (shift a b r) X R).card ≤ (solutions a b x R).card := by
  have pp := period_pos k
  refine card_le_card_of_injOn (fun t => period k*t+r) ?_ ?_
  · intro t ht
    obtain ⟨mem,sq,bound⟩ := mem_filter.mp ht
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.mul_pos pp lo).trans_le (Nat.le_add_right _ _),
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) r).trans le⟩,?_,?_,?_⟩
    · intro i
      rw [← mapped h hr]
      exact Int.natCast_pos.mpr (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (h i).1 pp) lo) _)
    · simp only [← mapped h hr, Int.toNat_natCast]
      exact sq
    · intro i
      rw [← mapped h hr,Int.toNat_natCast]
      exact bound i
  · intro t _ u _ e
    exact Nat.eq_of_mul_eq_mul_left pp (Nat.add_right_cancel e)
end
end MoveSieve

namespace MoveSieve
open OMA.S_mo_163405 UniformTuple Finset Real Filter
noncomputable section

lemma blockChoice {q D x T : ℕ} (hq : 0 < q) (hD : 0 < D) (hT : 2 ≤ T)
    (hx : q * T ^ D ≤ x) :
    ∃ y : ℕ, T ≤ y ∧ q * y ^ D ≤ x ∧ x ≤ q * 2^D * y^D := by
  have exists_large : ∃ n : ℕ, x < q * n ^ D :=
    ⟨x+1, Nat.lt_of_succ_le ((Nat.le_self_pow hD.ne' _).trans (Nat.le_mul_of_pos_left _ hq))⟩
  let j := Nat.find exists_large
  have hj : x < q * j^D := Nat.find_spec exists_large
  have hjT : T < j := by
    by_contra! h
    exact hj.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans hx)
  obtain ⟨y,he⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have lo : q * y^D ≤ x := le_of_not_gt (Nat.find_min exists_large (show y < j by omega))
  rw [he] at hj
  refine ⟨y,by omega,lo,hj.le.trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

lemma smallError (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ y : ℕ, N ≤ y → 2 ≤ y →
      (1+2*(k:ℝ)) * (log (y:ℝ))^k ≤ c/4*y := by
  have e := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (show (0:ℝ)<1 by norm_num)).def
    (show 0 < c/4/(1+2*(k:ℝ)) by positivity)
  obtain ⟨N,h⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually e)
  refine ⟨N,fun y hy h2 => ?_⟩
  have l : 0 < log (y:ℝ) := log_pos (by exact_mod_cast (show 1<y by omega))
  have w := h y hy
  simp only [rpow_natCast,rpow_one,norm_eq_abs,abs_of_pos (pow_pos l k),
    abs_of_nonneg (Nat.cast_nonneg y : (0:ℝ) ≤ y)] at w
  rw [div_mul_eq_mul_div] at w
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp w

lemma absorption {k y : ℕ} {c V₀ A : ℝ} (hy : 2 ≤ y)
    (e : (1+2*(k:ℝ)) * (log (y:ℝ))^k ≤ c/4*y)
    (d : c / (log (y:ℝ))^k ≤ V₀)
    (s : ((y:ℝ)^(E k+4))/2 * V₀ - (y:ℝ)^E k -
      k*(((y:ℝ)^(E k+4))/y + (y:ℝ)^(E k+3)) ≤ A) :
    c/4 * (y:ℝ)^(E k + 4) ≤ A * (log (y:ℝ))^k := by
  have yp : 1 < (y:ℝ) := by exact_mod_cast (show 1 < y by omega)
  have yn : (y:ℝ) ≠ 0 := by linarith
  have lp : 0 < log (y:ℝ) ^ k := pow_pos (log_pos yp) _
  have el : (y:ℝ)^E k ≤ (y:ℝ)^(E k+3) := pow_le_pow_right₀ yp.le (by omega)
  have sy : (y:ℝ)^(E k+4)/y = (y:ℝ)^(E k+3) := by rw [pow_succ,mul_div_cancel_right₀ _ yn]
  rw [sy] at s
  have s₁ := mul_le_mul_of_nonneg_right s lp.le
  have s₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ lp).mp d)
    (show 0 ≤ (y:ℝ)^(E k+4) by positivity)
  have s₃ := mul_le_mul_of_nonneg_right e (show 0 ≤ (y:ℝ)^(E k+3) by positivity)
  have s₄ := mul_le_mul_of_nonneg_right el lp.le
  rw [pow_succ] at s₁ s₂ ⊢
  linarith only [s₁,s₂,s₃,s₄]
end
end MoveSieve

open OMA.S_mo_163405 MoveSieve Real

theorem OMA.solution : type_of% @OMA.S_mo_163405.main := by
  intro k hk
  obtain ⟨c,hc,bnd⟩ := UniformTuple.finiteBound k hk
  obtain ⟨N,hN⟩ := smallError k hc
  let D := E k + 4
  let P := period k
  let q := 2*P+1
  let W := (N+k+2)*(P+1)^2
  have hp : 0 < P := period_pos _
  have hd : 0 < D := by unfold D; omega
  have hq : 0 < q := by unfold q; omega
  have hw : 0 < W := by unfold W; positivity
  let B := q * 2^D
  have hb : 0 < (B:ℝ) := by unfold B; positivity
  refine ⟨q*W^D,by positivity,c/4/B,by positivity,?_⟩
  intro M x a b h cross hl hx
  let T := W * (M+1)^3
  have big : N+k+2 ≤ T := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (P+1)^2)).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (M+1)^3))
  have ht : q*T^D ≤ x := by
    unfold T
    rw [mul_pow, ← mul_assoc, ← pow_mul]
    exact hx
  obtain ⟨y,hy,low,high⟩ := blockChoice hq hd (show 2 ≤ T by omega) ht
  have hc' : (P+1)^2*(M+1)^3 ≤ y := by
    refine le_trans ?_ hy
    unfold T W
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 2 ≤ y := by omega
  have yx : y ≤ x := (Nat.le_self_pow hd.ne' y).trans ((Nat.le_mul_of_pos_left _ hq).trans low)
  obtain ⟨r,hr,hu,havoid⟩ := progression M hl
  have rc : r ≤ P * y^D := by
    have t : M+1 ≤ y := le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) (M+1))
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < (P+1)^2)).trans hc')
    exact hu.trans (Nat.mul_le_mul_left _ (t.trans (Nat.le_self_pow hd.ne' _)))
  have fits : P * y^D + r ≤ x := by
    apply le_trans _ low
    unfold q
    rw [add_mul,one_mul,mul_assoc]
    omega
  have a1 := validBlock h cross hl hr hu havoid h2 hc'
  have a2 := transfer (R:=E k + 5) h hr fits
  obtain ⟨d,s⟩ := bnd y h2 (by omega)
  have s' := s _ _ _ _ _ (Nat.le_self_pow (by omega) _) a1
  push_cast at s'
  have a3 := absorption h2 (hN _ (by omega) h2) d s'
  have t1 : 1 < (y:ℝ) := by exact_mod_cast (show 1 < y by omega)
  have t2 : (y:ℝ) ≤ x := by exact_mod_cast yx
  have t3 : 0 < log (y:ℝ) := log_pos t1
  have t4 : 0 < log (x:ℝ) := log_pos (t1.trans_le t2)
  apply (div_le_iff₀ (pow_pos t4 k)).mpr
  calc
    c / 4 / (B:ℝ) * x ≤ c / 4 / (B:ℝ) * (B*(y:ℝ)^D) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast high) (by positivity)
    _ = c / 4 * (y:ℝ)^D := by rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']
    _ ≤ _ := a3
    _ ≤ (solutions a b x (E k + 5)).card * (log (x:ℝ))^k := by
      apply mul_le_mul _ (pow_le_pow_left₀ t3.le (Real.log_le_log (by linarith) t2) _) (by positivity) (by positivity)
      exact_mod_cast a2
