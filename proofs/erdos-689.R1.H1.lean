import OMAReductions.R_erdos_689_R1
import Mathlib

/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain. -/

section
open scoped BigOperators
namespace Erdos689
def coveredPrimes (n : ℕ) (a : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun p => p.Prime ∧ a p ≡ m [MOD p]
def coverage (n : ℕ) (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  (coveredPrimes n a m).card
def switch (a : ℕ → ℕ) (p r : ℕ) : ℕ → ℕ :=
  Function.update a p r
def robustSupport (n p : ℕ) (H : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ n → p ∣ m → 2 ≤ H m
theorem mem_coveredPrimes_iff {n m p : ℕ} {a : ℕ → ℕ} :
    p ∈ coveredPrimes n a m ↔
      1 ≤ p ∧ p ≤ n ∧ p.Prime ∧ a p ≡ m [MOD p] := by
  simp [coveredPrimes, and_assoc]
theorem robust_of_multiple_hits {n p J : ℕ} {H : ℕ → ℕ}
    (hcutoff : n < (J + 1) * p)
    (hhits : ∀ j : ℕ, 1 ≤ j → j ≤ J → 2 ≤ H (j * p)) :
    robustSupport n p H := by
  intro m hm hn hdiv
  obtain ⟨j, hj⟩ := hdiv
  have hmj : m = j * p := by simpa [Nat.mul_comm] using hj
  have hjpos : 1 ≤ j := by
    by_contra h
    have hz : j = 0 := by omega
    simp [hmj, hz] at hm
  have hjbound : j ≤ J := by
    by_contra h
    have hlarge : J + 1 ≤ j := by omega
    have hmul : (J + 1) * p ≤ j * p :=
      Nat.mul_le_mul_right p hlarge
    omega
  simpa [hmj] using hhits j hjpos hjbound
theorem zero_class_hit_iff_dvd {a : ℕ → ℕ} {p m : ℕ} (ha : a p = 0) :
    (a p ≡ m [MOD p]) ↔ p ∣ m := by
  rw [ha]
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp h.symm
  · intro h
    exact (Nat.modEq_zero_iff_dvd.mpr h).symm
theorem coveredPrimes_erase_switch (n m p r : ℕ) (a : ℕ → ℕ) :
    (coveredPrimes n (switch a p r) m).erase p =
      (coveredPrimes n a m).erase p := by
  classical
  ext q
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hqp, hcovered⟩
    refine ⟨hqp, ?_⟩
    rw [mem_coveredPrimes_iff] at hcovered ⊢
    simpa [switch, Function.update_of_ne hqp] using hcovered
  · rintro ⟨hqp, hcovered⟩
    refine ⟨hqp, ?_⟩
    rw [mem_coveredPrimes_iff] at hcovered ⊢
    simpa [switch, Function.update_of_ne hqp] using hcovered
theorem old_erase_subset_new (n m p r : ℕ) (a : ℕ → ℕ) :
    (coveredPrimes n a m).erase p ⊆ coveredPrimes n (switch a p r) m := by
  intro q hq
  have hnew : q ∈ (coveredPrimes n (switch a p r) m).erase p := by
    rw [coveredPrimes_erase_switch]
    exact hq
  exact Finset.mem_of_mem_erase hnew
theorem no_collateral_loss_of_old_nonhit {n m p r : ℕ} {a : ℕ → ℕ}
    (hold : ¬ a p ≡ m [MOD p]) :
    coverage n a m ≤ coverage n (switch a p r) m := by
  classical
  have hnotmem : p ∉ coveredPrimes n a m := by
    intro hp
    exact hold (mem_coveredPrimes_iff.mp hp).2.2.2
  have herase : (coveredPrimes n a m).erase p = coveredPrimes n a m :=
    Finset.erase_eq_self.mpr hnotmem
  have hsub := old_erase_subset_new n m p r a
  rw [herase] at hsub
  exact Finset.card_le_card hsub
theorem switching_gain_exactly_one {n m p r : ℕ} {a : ℕ → ℕ}
    (hp : p.Prime) (hpn : p ≤ n)
    (hold : ¬ a p ≡ m [MOD p]) (hnew : r ≡ m [MOD p]) :
    coverage n (switch a p r) m = coverage n a m + 1 := by
  classical
  have holdnot : p ∉ coveredPrimes n a m := by
    intro h
    exact hold (mem_coveredPrimes_iff.mp h).2.2.2
  have hnewmem : p ∈ coveredPrimes n (switch a p r) m := by
    apply mem_coveredPrimes_iff.mpr
    refine ⟨hp.one_le, hpn, hp, ?_⟩
    simpa [switch] using hnew
  have hcard := Finset.card_erase_add_one hnewmem
  rw [coveredPrimes_erase_switch, Finset.erase_eq_self.mpr holdnot] at hcard
  exact hcard.symm
theorem paired_targets_same_residue {A B P : ℕ} (h : B = A + P) :
    2 * A ≡ 2 * B [MOD P] := by
  simp [Nat.ModEq, h, Nat.mul_add, Nat.add_mod]
end Erdos689
end

section
namespace Erdos689
abbrev TripleEdge := ℕ × ℕ × ℕ
def sharesVertex (e f : TripleEdge) : Prop :=
  e.1 = f.1 ∨ e.2.1 = f.2.1 ∨ e.2.2 = f.2.2
def edgeNeighborhood (E : Finset TripleEdge) (e : TripleEdge) : Finset TripleEdge :=
  E.filter fun f => f.1 = e.1 ∨ f.2.1 = e.2.1 ∨ f.2.2 = e.2.2
def threePartiteMatching (M : Finset TripleEdge) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ sharesVertex e f
def maximalMatching (E M : Finset TripleEdge) : Prop :=
  M ⊆ E ∧ threePartiteMatching M ∧
    ∀ e ∈ E, ∃ f ∈ M, sharesVertex e f
theorem sharesVertex_refl (e : TripleEdge) : sharesVertex e e := by
  exact Or.inl rfl
theorem sharesVertex_symm {e f : TripleEdge} (h : sharesVertex e f) :
    sharesVertex f e := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)
theorem exists_maximalMatching (E : Finset TripleEdge) :
    ∃ M : Finset TripleEdge, maximalMatching E M := by
  classical
  induction E using Finset.induction_on with
  | empty =>
      refine ⟨∅, ?_⟩
      simp [maximalMatching, threePartiteMatching]
  | @insert e E _he ih =>
      obtain ⟨M, hsub, hmatching, hcover⟩ := ih
      by_cases hconflict : ∃ f ∈ M, sharesVertex e f
      · refine ⟨M, ?_, hmatching, ?_⟩
        · intro f hf
          exact Finset.mem_insert_of_mem (hsub hf)
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact hconflict
          · exact hcover f hf
      · refine ⟨insert e M, ?_, ?_, ?_⟩
        · intro f hf
          rcases Finset.mem_insert.mp hf with hfe | hf
          · subst f
            exact Finset.mem_insert_self e E
          · exact Finset.mem_insert_of_mem (hsub hf)
        · intro f hf g hg hfg hshare
          rcases Finset.mem_insert.mp hf with hfe | hf
          · subst f
            rcases Finset.mem_insert.mp hg with hge | hg
            · subst g
              exact hfg rfl
            · exact hconflict ⟨g, hg, hshare⟩
          · rcases Finset.mem_insert.mp hg with hge | hg
            · subst g
              exact hconflict ⟨f, hf, sharesVertex_symm hshare⟩
            · exact hmatching f hf g hg hfg hshare
        · intro f hf
          rcases Finset.mem_insert.mp hf with hfe | hf
          · subst f
            exact ⟨e, Finset.mem_insert_self e M, sharesVertex_refl e⟩
          · obtain ⟨g, hg, hshare⟩ := hcover f hf
            exact ⟨g, Finset.mem_insert_of_mem hg, hshare⟩
theorem edgeNeighborhood_eq_vertex_fibers (E : Finset TripleEdge) (e : TripleEdge) :
    edgeNeighborhood E e =
      ((E.filter fun f => f.1 = e.1) ∪
       (E.filter fun f => f.2.1 = e.2.1)) ∪
       (E.filter fun f => f.2.2 = e.2.2) := by
  classical
  ext f
  simp [edgeNeighborhood]
  tauto
theorem edgeNeighborhood_card_le_three_mul (E : Finset TripleEdge) (D : ℕ)
    (hx : ∀ x : ℕ, (E.filter fun e => e.1 = x).card ≤ D)
    (hy : ∀ y : ℕ, (E.filter fun e => e.2.1 = y).card ≤ D)
    (hz : ∀ z : ℕ, (E.filter fun e => e.2.2 = z).card ≤ D)
    (e : TripleEdge) :
    (edgeNeighborhood E e).card ≤ 3 * D := by
  rw [edgeNeighborhood_eq_vertex_fibers]
  have hxy := Finset.card_union_le
    (E.filter fun f => f.1 = e.1)
    (E.filter fun f => f.2.1 = e.2.1)
  have hxyz := Finset.card_union_le
    ((E.filter fun f => f.1 = e.1) ∪
     (E.filter fun f => f.2.1 = e.2.1))
    (E.filter fun f => f.2.2 = e.2.2)
  have hfirst := hx e.1
  have hsecond := hy e.2.1
  have hthird := hz e.2.2
  omega
theorem edges_subset_selected_neighborhoods {E M : Finset TripleEdge}
    (hmax : maximalMatching E M) :
    E ⊆ M.biUnion (edgeNeighborhood E) := by
  classical
  intro e he
  obtain ⟨f, hf, hshare⟩ := hmax.2.2 e he
  apply Finset.mem_biUnion.mpr
  refine ⟨f, hf, ?_⟩
  exact Finset.mem_filter.mpr ⟨he, hshare⟩
theorem maximalMatching_card_bound {E M : Finset TripleEdge} {D : ℕ}
    (hmax : maximalMatching E M)
    (hx : ∀ x : ℕ, (E.filter fun e => e.1 = x).card ≤ D)
    (hy : ∀ y : ℕ, (E.filter fun e => e.2.1 = y).card ≤ D)
    (hz : ∀ z : ℕ, (E.filter fun e => e.2.2 = z).card ≤ D) :
    E.card ≤ 3 * D * M.card := by
  classical
  calc
    E.card ≤ (M.biUnion (edgeNeighborhood E)).card :=
      Finset.card_le_card (edges_subset_selected_neighborhoods hmax)
    _ ≤ M.card * (3 * D) :=
      Finset.card_biUnion_le_card_mul M (edgeNeighborhood E) (3 * D)
        (fun e _ => edgeNeighborhood_card_le_three_mul E D hx hy hz e)
    _ = 3 * D * M.card := by ring
theorem exists_greedy_matching {E : Finset TripleEdge} {D : ℕ}
    (hx : ∀ x : ℕ, (E.filter fun e => e.1 = x).card ≤ D)
    (hy : ∀ y : ℕ, (E.filter fun e => e.2.1 = y).card ≤ D)
    (hz : ∀ z : ℕ, (E.filter fun e => e.2.2 = z).card ≤ D) :
    ∃ M : Finset TripleEdge,
      M ⊆ E ∧ threePartiteMatching M ∧ E.card ≤ 3 * D * M.card := by
  obtain ⟨M, hmax⟩ := exists_maximalMatching E
  exact ⟨M, hmax.1, hmax.2.1, maximalMatching_card_bound hmax hx hy hz⟩
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
def protectedPrimes (n : ℕ) (a : ℕ → ℕ) (R : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (coveredPrimes n a m).filter fun p => p ∉ R
def deficiency (n : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n, (2 - coverage n a m)
def protectedReserve (n : ℕ) (a : ℕ → ℕ) (R : Finset ℕ) : Prop :=
  ∀ p ∈ R, p.Prime ∧ p ≤ n ∧ a p = 0 ∧
    ∀ m ∈ Finset.Icc 1 n, p ∣ m → 2 ≤ (protectedPrimes n a R m).card
theorem protectedPrimes_subset_covered (n m : ℕ) (a : ℕ → ℕ) (R : Finset ℕ) :
    protectedPrimes n a R m ⊆ coveredPrimes n a m := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1
theorem protectedPrimes_switch_erase_subset {n m p r : ℕ}
    {a : ℕ → ℕ} {R : Finset ℕ} (hp : p ∈ R) :
    protectedPrimes n a R m ⊆
      protectedPrimes n (switch a p r) (R.erase p) m := by
  classical
  intro q hq
  obtain ⟨hcovered, hnotreserve⟩ := Finset.mem_filter.mp hq
  have hne : q ≠ p := by
    intro heq
    exact hnotreserve (heq.symm ▸ hp)
  apply Finset.mem_filter.mpr
  constructor
  · obtain ⟨hone, hbound, hprime, hmod⟩ := mem_coveredPrimes_iff.mp hcovered
    apply mem_coveredPrimes_iff.mpr
    refine ⟨hone, hbound, hprime, ?_⟩
    simpa [switch, hne] using hmod
  · intro herase
    exact hnotreserve (Finset.mem_of_mem_erase herase)
theorem protectedReserve_switch_erase {n p r : ℕ}
    {a : ℕ → ℕ} {R : Finset ℕ}
    (hreserve : protectedReserve n a R) (hp : p ∈ R) :
    protectedReserve n (switch a p r) (R.erase p) := by
  classical
  intro q hq
  have hqR : q ∈ R := Finset.mem_of_mem_erase hq
  have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
  obtain ⟨hprime, hbound, hzero, hprotected⟩ := hreserve q hqR
  refine ⟨hprime, hbound, ?_, ?_⟩
  · simpa [switch, hqne] using hzero
  · intro m hm hdiv
    exact (hprotected m hm hdiv).trans
      (Finset.card_le_card (protectedPrimes_switch_erase_subset hp))
theorem protectedReserve_not_dvd_deficient {n p m : ℕ}
    {a : ℕ → ℕ} {R : Finset ℕ}
    (hreserve : protectedReserve n a R) (hp : p ∈ R)
    (hm : m ∈ Finset.Icc 1 n) (hdeficient : coverage n a m < 2) :
    ¬ p ∣ m := by
  intro hdiv
  have hprotected := (hreserve p hp).2.2.2 m hm hdiv
  have hsubset := Finset.card_le_card (protectedPrimes_subset_covered n m a R)
  change (protectedPrimes n a R m).card ≤ coverage n a m at hsubset
  omega
theorem protectedReserve_switch_token_le {n p r m : ℕ}
    {a : ℕ → ℕ} {R : Finset ℕ}
    (hreserve : protectedReserve n a R) (hp : p ∈ R)
    (hm : m ∈ Finset.Icc 1 n) :
    2 - coverage n (switch a p r) m ≤ 2 - coverage n a m := by
  classical
  by_cases hhit : a p ≡ m [MOD p]
  · have hdiv : p ∣ m :=
      (zero_class_hit_iff_dvd (hreserve p hp).2.2.1).mp hhit
    have hprotected := (hreserve p hp).2.2.2 m hm hdiv
    have hsurvive := Finset.card_le_card
      (protectedPrimes_switch_erase_subset
        (n := n) (m := m) (r := r) (a := a) hp)
    have hsubset := Finset.card_le_card
      (protectedPrimes_subset_covered n m (switch a p r) (R.erase p))
    change (protectedPrimes n (switch a p r) (R.erase p) m).card ≤
      coverage n (switch a p r) m at hsubset
    omega
  · have hmonotone := no_collateral_loss_of_old_nonhit (n := n) (r := r) hhit
    omega
theorem protectedReserve_switch_target_gain {n p m : ℕ}
    {a : ℕ → ℕ} {R : Finset ℕ}
    (hreserve : protectedReserve n a R) (hp : p ∈ R)
    (hm : m ∈ Finset.Icc 1 n) (hdeficient : coverage n a m < 2) :
    coverage n (switch a p m) m = coverage n a m + 1 := by
  obtain ⟨hprime, hbound, hzero, _⟩ := hreserve p hp
  apply switching_gain_exactly_one hprime hbound
  · intro hhit
    exact protectedReserve_not_dvd_deficient hreserve hp hm hdeficient
      ((zero_class_hit_iff_dvd hzero).mp hhit)
  · exact Nat.ModEq.rfl
theorem protectedReserve_switch_deficiency_lt {n p m : ℕ}
    {a : ℕ → ℕ} {R : Finset ℕ}
    (hreserve : protectedReserve n a R) (hp : p ∈ R)
    (hm : m ∈ Finset.Icc 1 n) (hdeficient : coverage n a m < 2) :
    deficiency n (switch a p m) < deficiency n a := by
  unfold deficiency
  apply Finset.sum_lt_sum
  · intro q hq
    exact protectedReserve_switch_token_le hreserve hp hq
  · refine ⟨m, hm, ?_⟩
    have hgain := protectedReserve_switch_target_gain hreserve hp hm hdeficient
    omega
theorem deficiency_term_le {n m : ℕ} {a : ℕ → ℕ}
    (hm : m ∈ Finset.Icc 1 n) :
    2 - coverage n a m ≤ deficiency n a := by
  unfold deficiency
  exact Finset.single_le_sum
    (f := fun q => 2 - coverage n a q) (fun _ _ => Nat.zero_le _) hm
theorem exists_covering_of_protectedReserve {n : ℕ}
    {a : ℕ → ℕ} {R : Finset ℕ}
    (hreserve : protectedReserve n a R)
    (hbudget : deficiency n a ≤ R.card) :
    ∃ final : ℕ → ℕ,
      ∀ m ∈ Finset.Icc 1 n, 2 ≤ coverage n final m := by
  classical
  induction R using Finset.induction_on generalizing a with
  | empty =>
      refine ⟨a, ?_⟩
      intro m hm
      have hterm := deficiency_term_le (a := a) hm
      simp at hbudget
      omega
  | @insert p R hp ih =>
      by_cases hfinished : ∀ m ∈ Finset.Icc 1 n, 2 ≤ coverage n a m
      · exact ⟨a, hfinished⟩
      · push Not at hfinished
        obtain ⟨m, hm, hdeficient⟩ := hfinished
        have hpmem : p ∈ insert p R := Finset.mem_insert_self p R
        have hnext : protectedReserve n (switch a p m) R := by
          simpa [Finset.erase_insert hp] using
            (protectedReserve_switch_erase hreserve hpmem (r := m))
        have hdrop := protectedReserve_switch_deficiency_lt
          hreserve hpmem hm hdeficient
        have hnextbudget : deficiency n (switch a p m) ≤ R.card := by
          rw [Finset.card_insert_of_notMem hp] at hbudget
          omega
        exact ih hnext hnextbudget
end Erdos689
end

section
open Filter
open scoped Topology BigOperators
namespace Erdos689
def OfficialStatement : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 n,
    2 ≤ ((Finset.Icc 1 n).filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card
def PrimeNumberTheoremAP : Prop :=
  ∀ (q r : ℕ), 0 < q → Nat.Coprime r q →
    Filter.Tendsto
      (fun n : ℕ =>
        (((Finset.Icc 1 n).filter fun p => p.Prime ∧ p % q = r % q).card : ℝ) /
          ((n : ℝ) / Real.log n))
      Filter.atTop (nhds (1 / (q.totient : ℝ)))
def switchedHits (S : Finset ℕ) (b : ℕ → ℕ) (m : ℕ) : ℕ :=
  (S.filter fun s => b s ≡ m [MOD s]).card
def initialAssignment (S : Finset ℕ) (b : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p = 2 then 1 else if p ∈ S then b p else 0
def manuscriptEdge (S : Finset ℕ) (b : ℕ → ℕ)
    (n : ℕ) (τ ell : ℝ) (e : TripleEdge) : Prop :=
  let W := ∏ s ∈ S, s
  e.2.2.Prime ∧ e.2.1 = e.1 + e.2.2 ∧
  2 * e.1 ≤ n ∧ 2 * e.2.1 ≤ n ∧
  switchedHits S b (2 * e.1) = 0 ∧ switchedHits S b (2 * e.2.1) = 0 ∧
  τ * n < (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ (τ + ell) * n ∧
  (∃ d q : ℕ, d ∣ W ∧ q.Prime ∧ e.1 = d * q) ∧
  (∃ d q : ℕ, d ∣ W ∧ q.Prime ∧ e.2.1 = 2 * d * q)
def robustResidue (S : Finset ℕ) (b : ℕ → ℕ) (J r : ℕ) : Prop :=
  Nat.Coprime r (∏ s ∈ S, s) ∧
    ∀ j ∈ Finset.Icc 1 J, 2 ≤ switchedHits S b (j * r)
noncomputable def canonicalReserve (S : Finset ℕ) (b : ℕ → ℕ)
    (n J : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ p ∉ S ∧ robustResidue S b J p ∧ n < (J + 1) * p
noncomputable def robustResidues (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (∏ s ∈ S, s)).filter (robustResidue S b J)
noncomputable def robustManuscriptEdges (S : Finset ℕ) (b : ℕ → ℕ)
    (n J : ℕ) (τ ell : ℝ) : Finset TripleEdge := by
  classical
  exact ((Finset.Icc 1 n).product
    ((Finset.Icc 1 n).product (Finset.Icc 1 n))).filter fun e =>
      manuscriptEdge S b n τ ell e ∧ robustResidue S b J e.2.2
def UniformRobustManuscriptEdgeLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) (τ ell : ℝ),
      (∀ s ∈ S, s.Prime ∧ 3 < s ∧ J < s ∧ b s % s ≠ 0) →
      0 < τ → 0 < ell → τ + ell < 1 / 10 →
        ∀ᶠ n : ℕ in Filter.atTop,
          c * (((robustResidues S b J).card : ℝ) /
            (((∏ s ∈ S, s).totient : ℕ) : ℝ)) * ell * (n : ℝ) ^ 2 /
              (Real.log n) ^ 3 ≤
            ((robustManuscriptEdges S b n J τ ell).card : ℝ)
def FixedModulusTwoFormDegreeBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset ℕ) (b : ℕ → ℕ) (τ ell : ℝ),
      (∀ s ∈ S, s.Prime ∧ 3 < s ∧ b s % s ≠ 0) →
      0 < τ → 0 < ell → τ + ell < 1 / 10 →
        ∀ᶠ n : ℕ in Filter.atTop, ∀ E : Finset TripleEdge,
          (∀ e ∈ E, manuscriptEdge S b n τ ell e) →
          (∀ x : ℕ, ((E.filter fun e => e.1 = x).card : ℝ) ≤
            C * n / (Real.log n) ^ 2) ∧
          (∀ y : ℕ, ((E.filter fun e => e.2.1 = y).card : ℝ) ≤
            C * n / (Real.log n) ^ 2) ∧
          (∀ z : ℕ, ((E.filter fun e => e.2.2 = z).card : ℝ) ≤
            C * n / (Real.log n) ^ 2)
theorem switchedHits_le_protectedPrimes {n m : ℕ}
    {S R : Finset ℕ} {b : ℕ → ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s ∧ s ≤ n)
    (hdisjoint : Disjoint S R) :
    switchedHits S b m ≤
      (protectedPrimes n (initialAssignment S b) R m).card := by
  classical
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hmem, hhit⟩ := Finset.mem_filter.mp hs
  obtain ⟨hprime, hlarge, hbound⟩ := hsupport s hmem
  have htwo : s ≠ 2 := by omega
  apply Finset.mem_filter.mpr
  constructor
  · apply mem_coveredPrimes_iff.mpr
    refine ⟨hprime.one_le, hbound, hprime, ?_⟩
    simpa [initialAssignment, htwo, hmem] using hhit
  · intro hreserve
    exact Finset.disjoint_left.mp hdisjoint hmem hreserve
theorem initialAssignment_protectedReserve {n J : ℕ}
    {S : Finset ℕ} {b : ℕ → ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s ∧ s ≤ n) :
    protectedReserve n (initialAssignment S b) (canonicalReserve S b n J) := by
  classical
  have hdisjoint : Disjoint S (canonicalReserve S b n J) := by
    apply Finset.disjoint_left.mpr
    intro s hs hreserve
    have hdata := (Finset.mem_filter.mp hreserve).2
    exact hdata.2.2.1 hs
  intro p hp
  obtain ⟨hinterval, hprime, htwo, hnotS, hrobust, hcutoff⟩ :=
    Finset.mem_filter.mp hp
  have hbound : p ≤ n := (Finset.mem_Icc.mp hinterval).2
  refine ⟨hprime, hbound, ?_, ?_⟩
  · simp [initialAssignment, htwo, hnotS]
  · intro m hm hdiv
    have hsupporthits : robustSupport n p (switchedHits S b) :=
      robust_of_multiple_hits hcutoff (by
        intro j hj hJ
        exact hrobust.2 j (Finset.mem_Icc.mpr ⟨hj, hJ⟩))
    have hmhits := hsupporthits m
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 hdiv
    exact hmhits.trans (switchedHits_le_protectedPrimes hsupport hdisjoint)
theorem covering_of_explicit_matching_ledger {n D k : ℕ}
    (a₀ : ℕ → ℕ) (R : Finset ℕ) (E : Finset TripleEdge)
    (hdegree : 0 < D)
    (hx : ∀ x : ℕ, (E.filter fun e => e.1 = x).card ≤ D)
    (hy : ∀ y : ℕ, (E.filter fun e => e.2.1 = y).card ≤ D)
    (hz : ∀ z : ℕ, (E.filter fun e => e.2.2 = z).card ≤ D)
    (hedges : 3 * D * k ≤ E.card)
    (hsurplus : deficiency n a₀ ≤ R.card + k)
    (hrealize : ∀ M : Finset TripleEdge,
      M ⊆ E → threePartiteMatching M →
        ∃ a : ℕ → ℕ, ∃ available : Finset ℕ,
          protectedReserve n a available ∧
          available.card + M.card = R.card ∧
          deficiency n a + 2 * M.card ≤ deficiency n a₀) :
    ∃ final : ℕ → ℕ,
      ∀ m ∈ Finset.Icc 1 n, 2 ≤ coverage n final m := by
  obtain ⟨M, hsub, hmatching, hbound⟩ :=
    exists_greedy_matching hx hy hz
  have hmatching_size : k ≤ M.card := by
    apply Nat.le_of_mul_le_mul_left (hedges.trans hbound)
    exact Nat.mul_pos (by norm_num) hdegree
  obtain ⟨a, available, hprotected, havailable, hdrop⟩ :=
    hrealize M hsub hmatching
  apply exists_covering_of_protectedReserve hprotected
  omega
theorem officialStatement_iff_eventual_coverage :
    OfficialStatement ↔
      ∀ᶠ n : ℕ in Filter.atTop, ∃ a : ℕ → ℕ,
        ∀ m ∈ Finset.Icc 1 n, 2 ≤ coverage n a m := by
  rfl
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
def partialSwitch (a f : ℕ → ℕ) (L : Finset ℕ) : ℕ → ℕ :=
  fun p => if p ∈ L then f p else a p
def reserveHits (L : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  (L.filter fun p => f p ≡ m [MOD p]).card
def matchingLabels (M : Finset TripleEdge) : Finset ℕ :=
  M.image fun e => e.2.2
def matchingTargets (M : Finset TripleEdge) : Finset ℕ :=
  (M.image fun e => 2 * e.1) ∪ (M.image fun e => 2 * e.2.1)
noncomputable def matchingRepair (M : Finset TripleEdge) (p : ℕ) : ℕ :=
  if h : ∃ e ∈ M, e.2.2 = p then 2 * (Classical.choose h).1 else 0
theorem protectedPrimes_subset_partialSwitch {n m : ℕ}
    {a f : ℕ → ℕ} {R L : Finset ℕ} (hsub : L ⊆ R) :
    protectedPrimes n a R m ⊆
      protectedPrimes n (partialSwitch a f L) (R \ L) m := by
  classical
  intro p hp
  obtain ⟨hcovered, houtside⟩ := Finset.mem_filter.mp hp
  have hnotselected : p ∉ L := fun h => houtside (hsub h)
  apply Finset.mem_filter.mpr
  constructor
  · obtain ⟨hone, hbound, hprime, hhit⟩ :=
      mem_coveredPrimes_iff.mp hcovered
    apply mem_coveredPrimes_iff.mpr
    refine ⟨hone, hbound, hprime, ?_⟩
    simpa [partialSwitch, hnotselected] using hhit
  · intro hremaining
    exact houtside (Finset.mem_sdiff.mp hremaining).1
theorem protectedReserve_partialSwitch {n : ℕ}
    {a f : ℕ → ℕ} {R L : Finset ℕ}
    (hreserve : protectedReserve n a R) (hsub : L ⊆ R) :
    protectedReserve n (partialSwitch a f L) (R \ L) := by
  classical
  intro p hp
  obtain ⟨hreservep, hnotselected⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hprime, hbound, hzero, hprotected⟩ := hreserve p hreservep
  refine ⟨hprime, hbound, ?_, ?_⟩
  · simpa [partialSwitch, hnotselected] using hzero
  · intro m hm hdiv
    exact (hprotected m hm hdiv).trans
      (Finset.card_le_card (protectedPrimes_subset_partialSwitch hsub))
theorem coveredPrimes_partialSwitch_of_deficient {n m : ℕ}
    {a f : ℕ → ℕ} {R L : Finset ℕ}
    (hreserve : protectedReserve n a R) (hsub : L ⊆ R)
    (hm : m ∈ Finset.Icc 1 n) (hdeficient : coverage n a m < 2) :
    coveredPrimes n (partialSwitch a f L) m =
      coveredPrimes n a m ∪ (L.filter fun p => f p ≡ m [MOD p]) := by
  classical
  ext p
  by_cases hpselected : p ∈ L
  · have hpreserve : p ∈ R := hsub hpselected
    obtain ⟨hprime, hbound, hzero, _⟩ := hreserve p hpreserve
    have hold : p ∉ coveredPrimes n a m := by
      intro hcovered
      have hhit := (mem_coveredPrimes_iff.mp hcovered).2.2.2
      exact protectedReserve_not_dvd_deficient hreserve hpreserve hm hdeficient
        ((zero_class_hit_iff_dvd hzero).mp hhit)
    constructor
    · intro hcovered
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨hpselected, ?_⟩
      have hhit := (mem_coveredPrimes_iff.mp hcovered).2.2.2
      simpa [partialSwitch, hpselected] using hhit
    · intro hcovered
      rcases Finset.mem_union.mp hcovered with holdhit | hnewhit
      · exact False.elim (hold holdhit)
      · have hhit := (Finset.mem_filter.mp hnewhit).2
        apply mem_coveredPrimes_iff.mpr
        refine ⟨hprime.one_le, hbound, hprime, ?_⟩
        simpa [partialSwitch, hpselected] using hhit
  · constructor
    · intro hcovered
      apply Finset.mem_union.mpr
      left
      obtain ⟨hone, hbound, hprime, hhit⟩ :=
        mem_coveredPrimes_iff.mp hcovered
      apply mem_coveredPrimes_iff.mpr
      refine ⟨hone, hbound, hprime, ?_⟩
      simpa [partialSwitch, hpselected] using hhit
    · intro hcovered
      rcases Finset.mem_union.mp hcovered with holdhit | hnewhit
      · obtain ⟨hone, hbound, hprime, hhit⟩ :=
          mem_coveredPrimes_iff.mp holdhit
        apply mem_coveredPrimes_iff.mpr
        refine ⟨hone, hbound, hprime, ?_⟩
        simpa [partialSwitch, hpselected] using hhit
      · exact False.elim (hpselected (Finset.mem_filter.mp hnewhit).1)
theorem coverage_partialSwitch_of_deficient {n m : ℕ}
    {a f : ℕ → ℕ} {R L : Finset ℕ}
    (hreserve : protectedReserve n a R) (hsub : L ⊆ R)
    (hm : m ∈ Finset.Icc 1 n) (hdeficient : coverage n a m < 2) :
    coverage n (partialSwitch a f L) m =
      coverage n a m + reserveHits L f m := by
  classical
  unfold coverage reserveHits
  rw [coveredPrimes_partialSwitch_of_deficient hreserve hsub hm hdeficient]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro p hpold hpnew
  have hpselected := (Finset.mem_filter.mp hpnew).1
  have hpreserve : p ∈ R := hsub hpselected
  have hhit := (mem_coveredPrimes_iff.mp hpold).2.2.2
  exact protectedReserve_not_dvd_deficient hreserve hpreserve hm hdeficient
    ((zero_class_hit_iff_dvd (hreserve p hpreserve).2.2.1).mp hhit)
theorem partialSwitch_preserves_double {n m : ℕ}
    {a f : ℕ → ℕ} {R L : Finset ℕ}
    (hreserve : protectedReserve n a R) (hsub : L ⊆ R)
    (hm : m ∈ Finset.Icc 1 n) (hcovered : 2 ≤ coverage n a m) :
    2 ≤ coverage n (partialSwitch a f L) m := by
  classical
  by_cases hdiv : ∃ p ∈ R, p ∣ m
  · obtain ⟨p, hp, hpm⟩ := hdiv
    have hprotected := (hreserve p hp).2.2.2 m hm hpm
    have hsurvive := Finset.card_le_card
      (protectedPrimes_subset_partialSwitch
        (n := n) (a := a) (f := f) (m := m) hsub)
    have hsubset := Finset.card_le_card
      (protectedPrimes_subset_covered n m (partialSwitch a f L) (R \ L))
    change (protectedPrimes n (partialSwitch a f L) (R \ L) m).card ≤
      coverage n (partialSwitch a f L) m at hsubset
    omega
  · have hsubset : coveredPrimes n a m ⊆
        coveredPrimes n (partialSwitch a f L) m := by
      intro p hp
      have hnotselected : p ∉ L := by
        intro hselected
        have hpreserve := hsub hselected
        have hhit := (mem_coveredPrimes_iff.mp hp).2.2.2
        exact hdiv ⟨p, hpreserve,
          (zero_class_hit_iff_dvd (hreserve p hpreserve).2.2.1).mp hhit⟩
      obtain ⟨hone, hbound, hprime, hhit⟩ := mem_coveredPrimes_iff.mp hp
      apply mem_coveredPrimes_iff.mpr
      refine ⟨hone, hbound, hprime, ?_⟩
      simpa [partialSwitch, hnotselected] using hhit
    exact hcovered.trans (Finset.card_le_card hsubset)
theorem partialSwitch_deficiency_token {n m : ℕ}
    {a f : ℕ → ℕ} {R L : Finset ℕ}
    (hreserve : protectedReserve n a R) (hsub : L ⊆ R)
    (hm : m ∈ Finset.Icc 1 n) :
    2 - coverage n (partialSwitch a f L) m =
      (2 - coverage n a m) - reserveHits L f m := by
  by_cases hdeficient : coverage n a m < 2
  · have hgain := coverage_partialSwitch_of_deficient
      (f := f) hreserve hsub hm hdeficient
    omega
  · have hsafe := partialSwitch_preserves_double
      (f := f) hreserve hsub hm (by omega)
    omega
theorem partialSwitch_deficiency_le_of_targets {n : ℕ}
    {a f : ℕ → ℕ} {R L T : Finset ℕ}
    (hreserve : protectedReserve n a R) (hsub : L ⊆ R)
    (htargets : T ⊆ Finset.Icc 1 n)
    (hdeficient : ∀ m ∈ T, coverage n a m < 2)
    (hhits : ∀ m ∈ T, 0 < reserveHits L f m) :
    deficiency n (partialSwitch a f L) + T.card ≤ deficiency n a := by
  classical
  have hindicator :
      (∑ m ∈ Finset.Icc 1 n, if m ∈ T then 1 else 0) = T.card := by
    rw [← Finset.sum_filter]
    have heq : (Finset.Icc 1 n).filter (fun m => m ∈ T) = T := by
      ext m
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨htargets h, h⟩⟩
    simp [heq]
  have hsum :
      (∑ m ∈ Finset.Icc 1 n,
        ((2 - coverage n (partialSwitch a f L) m) +
          if m ∈ T then 1 else 0)) ≤
        ∑ m ∈ Finset.Icc 1 n, (2 - coverage n a m) := by
    apply Finset.sum_le_sum
    intro m hm
    have hexact := partialSwitch_deficiency_token
      (f := f) hreserve hsub hm
    by_cases hmem : m ∈ T
    · have hpositive := hhits m hmem
      have hmissing := hdeficient m hmem
      simp only [hmem, ↓reduceIte]
      omega
    · simp only [hmem, ↓reduceIte, Nat.add_zero]
      omega
  rw [Finset.sum_add_distrib, hindicator] at hsum
  exact hsum
theorem matchingLabels_card {M : Finset TripleEdge}
    (hmatching : threePartiteMatching M) :
    (matchingLabels M).card = M.card := by
  classical
  unfold matchingLabels
  apply Finset.card_image_of_injOn
  intro e he f hf heq
  by_contra hne
  exact hmatching e he f hf hne (Or.inr (Or.inr heq))
theorem matching_left_targets_card {M : Finset TripleEdge}
    (hmatching : threePartiteMatching M) :
    (M.image fun e => 2 * e.1).card = M.card := by
  classical
  apply Finset.card_image_of_injOn
  intro e he f hf heq
  change 2 * e.1 = 2 * f.1 at heq
  have hcoord : e.1 = f.1 := by omega
  by_contra hne
  exact hmatching e he f hf hne (Or.inl hcoord)
theorem matching_right_targets_card {M : Finset TripleEdge}
    (hmatching : threePartiteMatching M) :
    (M.image fun e => 2 * e.2.1).card = M.card := by
  classical
  apply Finset.card_image_of_injOn
  intro e he f hf heq
  change 2 * e.2.1 = 2 * f.2.1 at heq
  have hcoord : e.2.1 = f.2.1 := by omega
  by_contra hne
  exact hmatching e he f hf hne (Or.inr (Or.inl hcoord))
theorem matchingTargets_card {M : Finset TripleEdge}
    (hmatching : threePartiteMatching M)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e.1 ≠ f.2.1) :
    (matchingTargets M).card = 2 * M.card := by
  classical
  unfold matchingTargets
  have hdisjoint : Disjoint
      (M.image fun e => 2 * e.1) (M.image fun e => 2 * e.2.1) := by
    apply Finset.disjoint_left.mpr
    intro m hleft hright
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hleft
    obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp hright
    apply hcross e he f hf
    omega
  rw [Finset.card_union_of_disjoint hdisjoint,
    matching_left_targets_card hmatching,
    matching_right_targets_card hmatching]
  omega
theorem matchingRepair_eq {M : Finset TripleEdge} {e : TripleEdge}
    (hmatching : threePartiteMatching M) (he : e ∈ M) :
    matchingRepair M e.2.2 = 2 * e.1 := by
  classical
  have hexists : ∃ f ∈ M, f.2.2 = e.2.2 := ⟨e, he, rfl⟩
  unfold matchingRepair
  simp only [dif_pos hexists]
  have hchosen := Classical.choose_spec hexists
  have hsame : Classical.choose hexists = e := by
    by_contra hne
    exact hmatching (Classical.choose hexists) hchosen.1 e he hne
      (Or.inr (Or.inr hchosen.2))
  rw [hsame]
theorem matching_realizes_protected_ledger {n : ℕ}
    {a : ℕ → ℕ} {R : Finset ℕ} {E M : Finset TripleEdge}
    (hreserve : protectedReserve n a R)
    (hlabels : ∀ e ∈ E, e.2.2 ∈ R)
    (hleft : ∀ e ∈ E,
      2 * e.1 ∈ Finset.Icc 1 n ∧ coverage n a (2 * e.1) < 2)
    (hright : ∀ e ∈ E,
      2 * e.2.1 ∈ Finset.Icc 1 n ∧ coverage n a (2 * e.2.1) < 2)
    (hpaired : ∀ e ∈ E, 2 * e.1 ≡ 2 * e.2.1 [MOD e.2.2])
    (hcross : ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.2.1)
    (hsubmatching : M ⊆ E) (hmatching : threePartiteMatching M) :
    ∃ final : ℕ → ℕ, ∃ available : Finset ℕ,
      protectedReserve n final available ∧
      available.card + M.card = R.card ∧
      deficiency n final + 2 * M.card ≤ deficiency n a := by
  classical
  let L := matchingLabels M
  let f := matchingRepair M
  have hselected : L ⊆ R := by
    intro p hp
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hp
    subst p
    exact hlabels e (hsubmatching he)
  have htargetsubset : matchingTargets M ⊆ Finset.Icc 1 n := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
      subst m
      exact (hleft e (hsubmatching he)).1
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
      subst m
      exact (hright e (hsubmatching he)).1
  have htargetdeficient : ∀ m ∈ matchingTargets M, coverage n a m < 2 := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
      subst m
      exact (hleft e (hsubmatching he)).2
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
      subst m
      exact (hright e (hsubmatching he)).2
  have htargethits : ∀ m ∈ matchingTargets M, 0 < reserveHits L f m := by
    intro m hm
    unfold reserveHits
    apply Finset.card_pos.mpr
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
      subst m
      refine ⟨e.2.2, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      · change matchingRepair M e.2.2 ≡ 2 * e.1 [MOD e.2.2]
        rw [matchingRepair_eq hmatching he]
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
      subst m
      refine ⟨e.2.2, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      · change matchingRepair M e.2.2 ≡ 2 * e.2.1 [MOD e.2.2]
        rw [matchingRepair_eq hmatching he]
        exact hpaired e (hsubmatching he)
  have hcardtargets : (matchingTargets M).card = 2 * M.card :=
    matchingTargets_card hmatching (by
      intro e he g hg
      exact hcross e (hsubmatching he) g (hsubmatching hg))
  have hdrop := partialSwitch_deficiency_le_of_targets
    (f := f) hreserve hselected htargetsubset htargetdeficient htargethits
  rw [hcardtargets] at hdrop
  refine ⟨partialSwitch a f L, R \ L,
    protectedReserve_partialSwitch hreserve hselected, ?_, hdrop⟩
  have hdifference := Finset.card_sdiff_of_subset hselected
  have hcardlabels : L.card = M.card := matchingLabels_card hmatching
  have hcardbound : L.card ≤ R.card := Finset.card_le_card hselected
  omega
theorem covering_of_protected_matching {n D k : ℕ}
    (a : ℕ → ℕ) (R : Finset ℕ) (E : Finset TripleEdge)
    (hreserve : protectedReserve n a R)
    (hdegree : 0 < D)
    (hx : ∀ x : ℕ, (E.filter fun e => e.1 = x).card ≤ D)
    (hy : ∀ y : ℕ, (E.filter fun e => e.2.1 = y).card ≤ D)
    (hz : ∀ z : ℕ, (E.filter fun e => e.2.2 = z).card ≤ D)
    (hedges : 3 * D * k ≤ E.card)
    (hsurplus : deficiency n a ≤ R.card + k)
    (hlabels : ∀ e ∈ E, e.2.2 ∈ R)
    (hleft : ∀ e ∈ E,
      2 * e.1 ∈ Finset.Icc 1 n ∧ coverage n a (2 * e.1) < 2)
    (hright : ∀ e ∈ E,
      2 * e.2.1 ∈ Finset.Icc 1 n ∧ coverage n a (2 * e.2.1) < 2)
    (hpaired : ∀ e ∈ E, 2 * e.1 ≡ 2 * e.2.1 [MOD e.2.2])
    (hcross : ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.2.1) :
    ∃ final : ℕ → ℕ,
      ∀ m ∈ Finset.Icc 1 n, 2 ≤ coverage n final m := by
  apply covering_of_explicit_matching_ledger
    a R E hdegree hx hy hz hedges hsurplus
  intro M hsubmatching hmatching
  exact matching_realizes_protected_ledger hreserve hlabels hleft hright
    hpaired hcross hsubmatching hmatching
theorem covering_of_canonical_matching {n J D k : ℕ}
    (S : Finset ℕ) (b : ℕ → ℕ) (E : Finset TripleEdge)
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s ∧ s ≤ n)
    (hdegree : 0 < D)
    (hx : ∀ x : ℕ, (E.filter fun e => e.1 = x).card ≤ D)
    (hy : ∀ y : ℕ, (E.filter fun e => e.2.1 = y).card ≤ D)
    (hz : ∀ z : ℕ, (E.filter fun e => e.2.2 = z).card ≤ D)
    (hedges : 3 * D * k ≤ E.card)
    (hsurplus : deficiency n (initialAssignment S b) ≤
      (canonicalReserve S b n J).card + k)
    (hlabels : ∀ e ∈ E, e.2.2 ∈ canonicalReserve S b n J)
    (hleft : ∀ e ∈ E,
      2 * e.1 ∈ Finset.Icc 1 n ∧
        coverage n (initialAssignment S b) (2 * e.1) < 2)
    (hright : ∀ e ∈ E,
      2 * e.2.1 ∈ Finset.Icc 1 n ∧
        coverage n (initialAssignment S b) (2 * e.2.1) < 2)
    (hpaired : ∀ e ∈ E, 2 * e.1 ≡ 2 * e.2.1 [MOD e.2.2])
    (hcross : ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.2.1) :
    ∃ final : ℕ → ℕ,
      ∀ m ∈ Finset.Icc 1 n, 2 ≤ coverage n final m := by
  exact covering_of_protected_matching
    (initialAssignment S b) (canonicalReserve S b n J) E
    (initialAssignment_protectedReserve hsupport)
    hdegree hx hy hz hedges hsurplus hlabels hleft hright hpaired hcross
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
theorem prime_mem_of_dvd_support_product {S : Finset ℕ} {p : ℕ}
    (hprime : p.Prime) (hsupport : ∀ s ∈ S, s.Prime)
    (hdiv : p ∣ ∏ s ∈ S, s) :
    p ∈ S := by
  obtain ⟨s, hs, hps⟩ :=
    (hprime.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp hdiv
  have heq := (Nat.prime_dvd_prime_iff_eq hprime (hsupport s hs)).mp hps
  simpa [heq] using hs
theorem initialAssignment_even_smooth_prime_coverage {S : Finset ℕ}
    {b : ℕ → ℕ} {n d q : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime)
    (hdivisor : d ∣ ∏ s ∈ S, s)
    (hprime : q.Prime)
    (hmiss : switchedHits S b (2 * d * q) = 0) :
    coverage n (initialAssignment S b) (2 * d * q) ≤ 1 := by
  have hsubset :
      coveredPrimes n (initialAssignment S b) (2 * d * q) ⊆ {q} := by
    intro p hp
    obtain ⟨_, _, hpprime, hhit⟩ := mem_coveredPrimes_iff.mp hp
    have hpnotwo : p ≠ 2 := by
      intro htwo
      subst p
      simp [initialAssignment, Nat.ModEq, Nat.mul_mod] at hhit
    have hpnotS : p ∉ S := by
      intro hmem
      have haux : p ∈ S.filter (fun s => b s ≡ 2 * d * q [MOD s]) := by
        apply Finset.mem_filter.mpr
        refine ⟨hmem, ?_⟩
        simpa [initialAssignment, hpnotwo, hmem] using hhit
      have hpositive : 0 < switchedHits S b (2 * d * q) := by
        exact Finset.card_pos.mpr ⟨p, haux⟩
      omega
    have hzero : initialAssignment S b p = 0 := by
      simp [initialAssignment, hpnotwo, hpnotS]
    have hpdiv := (zero_class_hit_iff_dvd hzero).mp hhit
    rcases (hpprime.dvd_mul).mp hpdiv with hleft | hpq
    · rcases (hpprime.dvd_mul).mp hleft with hptwo | hpd
      · exact False.elim (hpnotwo
          ((Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp hptwo))
      · exact False.elim (hpnotS (prime_mem_of_dvd_support_product
          hpprime hsupport (dvd_trans hpd hdivisor)))
    · have heq := (Nat.prime_dvd_prime_iff_eq hpprime hprime).mp hpq
      simp [heq]
  change (coveredPrimes n (initialAssignment S b) (2 * d * q)).card ≤ 1
  simpa using Finset.card_le_card hsubset
theorem initialAssignment_four_smooth_prime_coverage {S : Finset ℕ}
    {b : ℕ → ℕ} {n d q : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime)
    (hdivisor : d ∣ ∏ s ∈ S, s)
    (hprime : q.Prime)
    (hmiss : switchedHits S b (4 * d * q) = 0) :
    coverage n (initialAssignment S b) (4 * d * q) ≤ 1 := by
  have hsubset :
      coveredPrimes n (initialAssignment S b) (4 * d * q) ⊆ {q} := by
    intro p hp
    obtain ⟨_, _, hpprime, hhit⟩ := mem_coveredPrimes_iff.mp hp
    have hpnotwo : p ≠ 2 := by
      intro htwo
      subst p
      simp [initialAssignment, Nat.ModEq, Nat.mul_mod] at hhit
    have hpnotS : p ∉ S := by
      intro hmem
      have haux : p ∈ S.filter (fun s => b s ≡ 4 * d * q [MOD s]) := by
        apply Finset.mem_filter.mpr
        refine ⟨hmem, ?_⟩
        simpa [initialAssignment, hpnotwo, hmem] using hhit
      have hpositive : 0 < switchedHits S b (4 * d * q) := by
        exact Finset.card_pos.mpr ⟨p, haux⟩
      omega
    have hzero : initialAssignment S b p = 0 := by
      simp [initialAssignment, hpnotwo, hpnotS]
    have hpdiv := (zero_class_hit_iff_dvd hzero).mp hhit
    rcases (hpprime.dvd_mul).mp hpdiv with hleft | hpq
    · rcases (hpprime.dvd_mul).mp hleft with hpfour | hpd
      · have hpfactor : p ∣ 2 * 2 := by simpa using hpfour
        rcases (hpprime.dvd_mul).mp hpfactor with hptwo | hptwo
        · exact False.elim (hpnotwo
            ((Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp hptwo))
        · exact False.elim (hpnotwo
            ((Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp hptwo))
      · exact False.elim (hpnotS (prime_mem_of_dvd_support_product
          hpprime hsupport (dvd_trans hpd hdivisor)))
    · have heq := (Nat.prime_dvd_prime_iff_eq hpprime hprime).mp hpq
      simp [heq]
  change (coveredPrimes n (initialAssignment S b) (4 * d * q)).card ≤ 1
  simpa using Finset.card_le_card hsubset
theorem manuscriptEdge_left_deficient {S : Finset ℕ} {b : ℕ → ℕ}
    {n : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hsupport : ∀ s ∈ S, s.Prime)
    (hedge : manuscriptEdge S b n τ ell e) :
    coverage n (initialAssignment S b) (2 * e.1) < 2 := by
  obtain ⟨_, _, _, _, hmiss, _, _, _,
    ⟨d, q, hdivisor, hprime, hrepr⟩, _⟩ := hedge
  have htarget : 2 * e.1 = 2 * d * q := by
    rw [hrepr]
    ring
  rw [htarget] at hmiss ⊢
  have hcoverage := initialAssignment_even_smooth_prime_coverage
    (n := n) hsupport hdivisor hprime hmiss
  omega
theorem manuscriptEdge_right_deficient {S : Finset ℕ} {b : ℕ → ℕ}
    {n : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hsupport : ∀ s ∈ S, s.Prime)
    (hedge : manuscriptEdge S b n τ ell e) :
    coverage n (initialAssignment S b) (2 * e.2.1) < 2 := by
  obtain ⟨_, _, _, _, _, hmiss, _, _, _,
    ⟨d, q, hdivisor, hprime, hrepr⟩⟩ := hedge
  have htarget : 2 * e.2.1 = 4 * d * q := by
    rw [hrepr]
    ring
  rw [htarget] at hmiss ⊢
  have hcoverage := initialAssignment_four_smooth_prime_coverage
    (n := n) hsupport hdivisor hprime hmiss
  omega
theorem manuscriptEdge_paired_targets {S : Finset ℕ} {b : ℕ → ℕ}
    {n : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hedge : manuscriptEdge S b n τ ell e) :
    2 * e.1 ≡ 2 * e.2.1 [MOD e.2.2] := by
  exact paired_targets_same_residue hedge.2.1
theorem manuscriptEdge_right_even {S : Finset ℕ} {b : ℕ → ℕ}
    {n : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hedge : manuscriptEdge S b n τ ell e) :
    e.2.1 % 2 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨d, q, _, _, hrepr⟩⟩ := hedge
  rw [hrepr, Nat.mul_assoc]
  simp
theorem manuscriptEdge_left_odd {S : Finset ℕ} {b : ℕ → ℕ}
    {n : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hedge : manuscriptEdge S b n τ ell e)
    (hlabel : e.2.2 ≠ 2) :
    e.1 % 2 = 1 := by
  have hright := manuscriptEdge_right_even hedge
  have hprime := hedge.1
  have hodd := hprime.eq_two_or_odd.resolve_left hlabel
  have hrelation := hedge.2.1
  omega
theorem manuscriptEdges_cross_disjoint {S : Finset ℕ} {b : ℕ → ℕ}
    {n : ℕ} {τ ell : ℝ} {e f : TripleEdge}
    (he : manuscriptEdge S b n τ ell e)
    (hf : manuscriptEdge S b n τ ell f)
    (hlabel : e.2.2 ≠ 2) :
    e.1 ≠ f.2.1 := by
  have hleft := manuscriptEdge_left_odd he hlabel
  have hright := manuscriptEdge_right_even hf
  intro heq
  omega
theorem manuscriptEdge_left_target_mem {S : Finset ℕ} {b : ℕ → ℕ}
    {n : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hedge : manuscriptEdge S b n τ ell e) (hpositive : 0 < e.1) :
    2 * e.1 ∈ Finset.Icc 1 n := by
  apply Finset.mem_Icc.mpr
  have hbound := hedge.2.2.1
  omega
theorem manuscriptEdge_right_target_mem {S : Finset ℕ} {b : ℕ → ℕ}
    {n : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hedge : manuscriptEdge S b n τ ell e) (hpositive : 0 < e.2.1) :
    2 * e.2.1 ∈ Finset.Icc 1 n := by
  apply Finset.mem_Icc.mpr
  have hbound := hedge.2.2.2.1
  omega
theorem covering_of_manuscript_edges {n J D k : ℕ}
    (S : Finset ℕ) (b : ℕ → ℕ) (τ ell : ℝ)
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s ∧ s ≤ n)
    (hdegree : 0 < D)
    (hx : ∀ x : ℕ,
      ((robustManuscriptEdges S b n J τ ell).filter fun e => e.1 = x).card ≤ D)
    (hy : ∀ y : ℕ,
      ((robustManuscriptEdges S b n J τ ell).filter fun e => e.2.1 = y).card ≤ D)
    (hz : ∀ z : ℕ,
      ((robustManuscriptEdges S b n J τ ell).filter fun e => e.2.2 = z).card ≤ D)
    (hedges : 3 * D * k ≤ (robustManuscriptEdges S b n J τ ell).card)
    (hsurplus : deficiency n (initialAssignment S b) ≤
      (canonicalReserve S b n J).card + k)
    (hlabels : ∀ e ∈ robustManuscriptEdges S b n J τ ell,
      e.2.2 ∈ canonicalReserve S b n J) :
    ∃ final : ℕ → ℕ,
      ∀ m ∈ Finset.Icc 1 n, 2 ≤ coverage n final m := by
  classical
  have hprimes : ∀ s ∈ S, s.Prime := fun s hs => (hsupport s hs).1
  apply covering_of_canonical_matching S b
    (robustManuscriptEdges S b n J τ ell)
    hsupport hdegree hx hy hz hedges hsurplus hlabels
  · intro e he
    have hdata := Finset.mem_filter.mp he
    have hedge := hdata.2.1
    have hcoordinate := (Finset.mem_product.mp hdata.1).1
    have hpositive : 0 < e.1 := by
      have := (Finset.mem_Icc.mp hcoordinate).1
      omega
    exact ⟨manuscriptEdge_left_target_mem hedge hpositive,
      manuscriptEdge_left_deficient hprimes hedge⟩
  · intro e he
    have hdata := Finset.mem_filter.mp he
    have hedge := hdata.2.1
    have hcoordinate :=
      (Finset.mem_product.mp (Finset.mem_product.mp hdata.1).2).1
    have hpositive : 0 < e.2.1 := by
      have := (Finset.mem_Icc.mp hcoordinate).1
      omega
    exact ⟨manuscriptEdge_right_target_mem hedge hpositive,
      manuscriptEdge_right_deficient hprimes hedge⟩
  · intro e he
    exact manuscriptEdge_paired_targets (Finset.mem_filter.mp he).2.1
  · intro e he f hf
    have hfirst := (Finset.mem_filter.mp he).2.1
    have hsecond := (Finset.mem_filter.mp hf).2.1
    have hlabel := (Finset.mem_filter.mp (hlabels e he)).2.2.1
    exact manuscriptEdges_cross_disjoint hfirst hsecond hlabel
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
theorem robustResidue_prime_not_mem_support {S : Finset ℕ}
    {b : ℕ → ℕ} {J p : ℕ}
    (hprime : p.Prime) (hrobust : robustResidue S b J p) :
    p ∉ S := by
  intro hp
  have hdiv : p ∣ ∏ s ∈ S, s :=
    Finset.dvd_prod_of_mem (fun s : ℕ => s) hp
  exact (hprime.coprime_iff_not_dvd.mp hrobust.1) hdiv
theorem manuscriptEdge_label_ne_two_of_cutoff {S : Finset ℕ}
    {b : ℕ → ℕ} {n : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hedge : manuscriptEdge S b n τ ell e)
    (hlarge : (2 : ℝ) ≤ τ * n) :
    e.2.2 ≠ 2 := by
  obtain ⟨_, _, _, _, _, _, hlower, _, _, _⟩ := hedge
  intro heq
  norm_num [heq] at hlower
  linarith
theorem manuscriptEdge_label_multiple_cutoff {S : Finset ℕ}
    {b : ℕ → ℕ} {n J : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hedge : manuscriptEdge S b n τ ell e)
    (hscale : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ) :
    n < (J + 1) * e.2.2 := by
  obtain ⟨_, _, _, _, _, _, hlower, _, _, _⟩ := hedge
  have hfirst : (n : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * (τ * n) := by
    calc
      (n : ℝ) = 1 * n := by ring
      _ ≤ (((J + 1 : ℕ) : ℝ) * τ) * n :=
        mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg n)
      _ = ((J + 1 : ℕ) : ℝ) * (τ * n) := by ring
  have hpositive : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.zero_lt_succ J
  have hsecond := mul_lt_mul_of_pos_left hlower hpositive
  have hreal : (n : ℝ) < (((J + 1) * e.2.2 : ℕ) : ℝ) := by
    simpa using hfirst.trans_lt hsecond
  exact_mod_cast hreal
theorem robustManuscriptEdge_label_mem_canonicalReserve {S : Finset ℕ}
    {b : ℕ → ℕ} {n J : ℕ} {τ ell : ℝ} {e : TripleEdge}
    (hlarge : (2 : ℝ) ≤ τ * n)
    (hscale : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ)
    (he : e ∈ robustManuscriptEdges S b n J τ ell) :
    e.2.2 ∈ canonicalReserve S b n J := by
  classical
  obtain ⟨hcoordinates, hedge, hrobust⟩ := Finset.mem_filter.mp he
  have hinterval :=
    (Finset.mem_product.mp (Finset.mem_product.mp hcoordinates).2).2
  apply Finset.mem_filter.mpr
  refine ⟨hinterval, hedge.1,
    manuscriptEdge_label_ne_two_of_cutoff hedge hlarge, ?_,
    hrobust, manuscriptEdge_label_multiple_cutoff hedge hscale⟩
  exact robustResidue_prime_not_mem_support hedge.1 hrobust
theorem covering_of_manuscript_scalar_bounds {n J D k : ℕ}
    (S : Finset ℕ) (b : ℕ → ℕ) (τ ell : ℝ)
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s ∧ s ≤ n)
    (hlarge : (2 : ℝ) ≤ τ * n)
    (hscale : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ)
    (hdegree : 0 < D)
    (hx : ∀ x : ℕ,
      ((robustManuscriptEdges S b n J τ ell).filter fun e => e.1 = x).card ≤ D)
    (hy : ∀ y : ℕ,
      ((robustManuscriptEdges S b n J τ ell).filter fun e => e.2.1 = y).card ≤ D)
    (hz : ∀ z : ℕ,
      ((robustManuscriptEdges S b n J τ ell).filter fun e => e.2.2 = z).card ≤ D)
    (hedges : 3 * D * k ≤ (robustManuscriptEdges S b n J τ ell).card)
    (hsurplus : deficiency n (initialAssignment S b) ≤
      (canonicalReserve S b n J).card + k) :
    ∃ final : ℕ → ℕ,
      ∀ m ∈ Finset.Icc 1 n, 2 ≤ coverage n final m := by
  apply covering_of_manuscript_edges
    S b τ ell hsupport hdegree hx hy hz hedges hsurplus
  intro e he
  exact robustManuscriptEdge_label_mem_canonicalReserve hlarge hscale he
theorem eventually_manuscript_edge_lower_cutoff {τ : ℝ} (hpositive : 0 < τ) :
    ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ τ * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) / τ)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv : (2 : ℝ) / τ ≤ n := (le_of_lt hN).trans hcast
  have hmul := (div_le_iff₀ hpositive).mp hdiv
  nlinarith
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
structure ActualManuscriptScalarData
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) (τ ell : ℝ) (n : ℕ) where
  degree : ℕ
  requiredMatching : ℕ
  degree_positive : 0 < degree
  matching_positive : 0 < requiredMatching
  degree_left : ∀ x : ℕ,
    ((robustManuscriptEdges S b n J τ ell).filter fun e => e.1 = x).card ≤ degree
  degree_right : ∀ y : ℕ,
    ((robustManuscriptEdges S b n J τ ell).filter fun e => e.2.1 = y).card ≤ degree
  degree_label : ∀ z : ℕ,
    ((robustManuscriptEdges S b n J τ ell).filter fun e => e.2.2 = z).card ≤ degree
  enough_edges :
    3 * degree * requiredMatching ≤ (robustManuscriptEdges S b n J τ ell).card
  reserve_surplus :
    deficiency n (initialAssignment S b) ≤
      (canonicalReserve S b n J).card + requiredMatching
theorem eventually_support_primes_available
    (S : Finset ℕ)
    (hsupport : ∀ s ∈ S, s.Prime) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ s ∈ S, s ≤ n := by
  let W : ℕ := ∏ s ∈ S, s
  have hpositive : 0 < W := by
    dsimp [W]
    exact Finset.prod_pos fun s hs => (hsupport s hs).pos
  filter_upwards [Filter.eventually_ge_atTop W] with n hn s hs
  have hdiv : s ∣ W := by
    dsimp [W]
    exact Finset.dvd_prod_of_mem (fun s : ℕ => s) hs
  exact (Nat.le_of_dvd hpositive hdiv).trans hn
theorem covering_of_actual_manuscript_scalar_data
    {S : Finset ℕ} {b : ℕ → ℕ} {J n : ℕ} {τ ell : ℝ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s ∧ s ≤ n)
    (hcutoff : (2 : ℝ) ≤ τ * n)
    (hscale : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ)
    (data : ActualManuscriptScalarData S b J τ ell n) :
    ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 n, 2 ≤ coverage n a m := by
  exact covering_of_manuscript_scalar_bounds S b τ ell
    hsupport hcutoff hscale data.degree_positive
    data.degree_left data.degree_right data.degree_label
    data.enough_edges data.reserve_surplus
theorem officialStatement_of_eventual_actual_manuscript_scalar_data
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) (τ ell : ℝ)
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s)
    (htau : 0 < τ)
    (hscale : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ)
    (hscalar : ∀ᶠ n : ℕ in Filter.atTop,
      Nonempty (ActualManuscriptScalarData S b J τ ell n)) :
    OfficialStatement := by
  rw [officialStatement_iff_eventual_coverage]
  have havailable := eventually_support_primes_available S
    (fun s hs => (hsupport s hs).1)
  have hcutoff := eventually_manuscript_edge_lower_cutoff htau
  filter_upwards [hscalar, havailable, hcutoff] with n hdata hn hlarge
  obtain ⟨data⟩ := hdata
  exact covering_of_actual_manuscript_scalar_data
    (fun s hs => ⟨(hsupport s hs).1, (hsupport s hs).2, hn s hs⟩)
    hlarge hscale data
end Erdos689
end

section
open Filter
open scoped Topology
namespace Erdos689
abbrev _root_.OMAStop1 : Prop :=
  PrimeNumberTheoremAP
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
theorem switchedHits_eq_of_mod_product_eq
    {S : Finset ℕ} {b : ℕ → ℕ} {m m' : ℕ}
    (hmod : m % (∏ s ∈ S, s) = m' % (∏ s ∈ S, s)) :
    switchedHits S b m = switchedHits S b m' := by
  unfold switchedHits
  congr 1
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hs, hhit⟩
    refine ⟨hs, ?_⟩
    have hdiv : s ∣ ∏ t ∈ S, t :=
      Finset.dvd_prod_of_mem (fun t : ℕ => t) hs
    have hresidue : m % s = m' % s := by
      calc
        m % s = (m % (∏ t ∈ S, t)) % s :=
          (Nat.mod_mod_of_dvd m hdiv).symm
        _ = (m' % (∏ t ∈ S, t)) % s := by rw [hmod]
        _ = m' % s := Nat.mod_mod_of_dvd m' hdiv
    change b s % s = m % s at hhit
    change b s % s = m' % s
    exact hhit.trans hresidue
  · rintro ⟨hs, hhit⟩
    refine ⟨hs, ?_⟩
    have hdiv : s ∣ ∏ t ∈ S, t :=
      Finset.dvd_prod_of_mem (fun t : ℕ => t) hs
    have hresidue : m % s = m' % s := by
      calc
        m % s = (m % (∏ t ∈ S, t)) % s :=
          (Nat.mod_mod_of_dvd m hdiv).symm
        _ = (m' % (∏ t ∈ S, t)) % s := by rw [hmod]
        _ = m' % s := Nat.mod_mod_of_dvd m' hdiv
    change b s % s = m' % s at hhit
    change b s % s = m % s
    exact hhit.trans hresidue.symm
theorem robustResidue_iff_of_mod_product_eq
    {S : Finset ℕ} {b : ℕ → ℕ} {J r r' : ℕ}
    (hmod : r % (∏ s ∈ S, s) = r' % (∏ s ∈ S, s)) :
    robustResidue S b J r ↔ robustResidue S b J r' := by
  let W := ∏ s ∈ S, s
  have hcoprime : Nat.Coprime r W ↔ Nat.Coprime r' W := by
    change Nat.gcd r W = 1 ↔ Nat.gcd r' W = 1
    have hfirst : Nat.gcd r W = Nat.gcd (r % W) W := by
      rw [Nat.gcd_comm r W, Nat.gcd_rec]
    have hsecond : Nat.gcd r' W = Nat.gcd (r' % W) W := by
      rw [Nat.gcd_comm r' W, Nat.gcd_rec]
    rw [hfirst, hsecond]
    change Nat.gcd (r % (∏ s ∈ S, s)) W = 1 ↔
      Nat.gcd (r' % (∏ s ∈ S, s)) W = 1
    rw [hmod]
  constructor
  · rintro ⟨hunit, hhits⟩
    refine ⟨hcoprime.mp hunit, ?_⟩
    intro j hj
    have hproduct : (j * r) % (∏ s ∈ S, s) =
        (j * r') % (∏ s ∈ S, s) := by
      calc
        (j * r) % (∏ s ∈ S, s) =
            (j % (∏ s ∈ S, s) * (r % (∏ s ∈ S, s))) %
              (∏ s ∈ S, s) := Nat.mul_mod j r _
        _ = (j % (∏ s ∈ S, s) * (r' % (∏ s ∈ S, s))) %
              (∏ s ∈ S, s) := by rw [hmod]
        _ = (j * r') % (∏ s ∈ S, s) := (Nat.mul_mod j r' _).symm
    rw [← switchedHits_eq_of_mod_product_eq hproduct]
    exact hhits j hj
  · rintro ⟨hunit, hhits⟩
    refine ⟨hcoprime.mpr hunit, ?_⟩
    intro j hj
    have hproduct : (j * r) % (∏ s ∈ S, s) =
        (j * r') % (∏ s ∈ S, s) := by
      calc
        (j * r) % (∏ s ∈ S, s) =
            (j % (∏ s ∈ S, s) * (r % (∏ s ∈ S, s))) %
              (∏ s ∈ S, s) := Nat.mul_mod j r _
        _ = (j % (∏ s ∈ S, s) * (r' % (∏ s ∈ S, s))) %
              (∏ s ∈ S, s) := by rw [hmod]
        _ = (j * r') % (∏ s ∈ S, s) := (Nat.mul_mod j r' _).symm
    rw [switchedHits_eq_of_mod_product_eq hproduct]
    exact hhits j hj
theorem mem_robustResidues_mod_iff {S : Finset ℕ}
    {b : ℕ → ℕ} {J p : ℕ}
    (hsupport : ∀ s ∈ S, 0 < s) :
    p % (∏ s ∈ S, s) ∈ robustResidues S b J ↔
      robustResidue S b J p := by
  classical
  have hproduct : 0 < ∏ s ∈ S, s :=
    Finset.prod_pos hsupport
  change p % (∏ s ∈ S, s) ∈
    (Finset.range (∏ s ∈ S, s)).filter (robustResidue S b J) ↔ _
  rw [Finset.mem_filter, Finset.mem_range]
  have hequiv := robustResidue_iff_of_mod_product_eq
    (S := S) (b := b) (J := J) (r := p) (r' := p % (∏ s ∈ S, s))
    (by simp)
  constructor
  · exact fun h => hequiv.mpr h.2
  · exact fun h => ⟨Nat.mod_lt p hproduct, hequiv.mp h⟩
noncomputable def robustPrimeTargets (S : Finset ℕ) (b : ℕ → ℕ)
    (J n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun p => p.Prime ∧ robustResidue S b J p
theorem robustPrimeTargets_card_eq_sum_progressions
    (S : Finset ℕ) (b : ℕ → ℕ) (J n : ℕ)
    (hsupport : ∀ s ∈ S, 0 < s) :
    (robustPrimeTargets S b J n).card =
      ∑ r ∈ robustResidues S b J,
        ((Finset.Icc 1 n).filter fun p =>
          p.Prime ∧ p % (∏ s ∈ S, s) = r % (∏ s ∈ S, s)).card := by
  classical
  let W := ∏ s ∈ S, s
  let R := robustResidues S b J
  let classes : ℕ → Finset ℕ := fun r =>
    (Finset.Icc 1 n).filter fun p => p.Prime ∧ p % W = r % W
  have hunion : robustPrimeTargets S b J n = R.biUnion classes := by
    ext p
    simp only [robustPrimeTargets, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hinterval, hprime, hrobust⟩
      refine ⟨p % W, (mem_robustResidues_mod_iff hsupport).mpr hrobust, ?_⟩
      exact Finset.mem_filter.mpr
        ⟨hinterval, hprime, by simp⟩
    · rintro ⟨r, hr, hp⟩
      obtain ⟨hinterval, hprime, hmod⟩ := Finset.mem_filter.mp hp
      have hrobust_r : robustResidue S b J r :=
        (Finset.mem_filter.mp hr).2
      have hrobust_p :=
        (robustResidue_iff_of_mod_product_eq (S := S) (b := b) (J := J)
          hmod).mpr hrobust_r
      exact ⟨hinterval, hprime, hrobust_p⟩
  have hdisjoint : (↑R : Set ℕ).PairwiseDisjoint classes := by
    intro r hr r' hr' hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have hfirst := (Finset.mem_filter.mp hp).2.2
    have hsecond := (Finset.mem_filter.mp hp').2.2
    have heq : r % W = r' % W := hfirst.symm.trans hsecond
    have hrlt : r < W :=
      Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr'lt : r' < W :=
      Finset.mem_range.mp (Finset.mem_filter.mp hr').1
    exact hne (by simpa [Nat.mod_eq_of_lt hrlt,
      Nat.mod_eq_of_lt hr'lt] using heq)
  rw [hunion, Finset.card_biUnion hdisjoint]
theorem robustPrimeTargets_asymptotic (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ)
    (hsupport : ∀ s ∈ S, 0 < s) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((robustPrimeTargets S b J n).card : ℝ) /
          ((n : ℝ) / Real.log n))
      Filter.atTop
      (nhds (((robustResidues S b J).card : ℝ) /
        (((∏ s ∈ S, s).totient : ℕ) : ℝ))) := by
  classical
  let W := ∏ s ∈ S, s
  have hpositive : 0 < W := Finset.prod_pos hsupport
  have hsum := tendsto_finsetSum (robustResidues S b J) (fun r hr =>
    hOMAStop1 W r hpositive
      (Finset.mem_filter.mp hr).2.1)
  convert hsum using 1
  · funext n
    rw [robustPrimeTargets_card_eq_sum_progressions S b J n hsupport]
    simp only [Nat.cast_sum, Finset.sum_div]
    rfl
  · simp [div_eq_mul_inv, W]
theorem canonicalReserve_eq_robustPrimeTargets_sdiff
    (S : Finset ℕ) (b : ℕ → ℕ) (J n : ℕ)
    (hn : 2 * (J + 1) ≤ n) :
    canonicalReserve S b n J =
      robustPrimeTargets S b J n \
        robustPrimeTargets S b J (n / (J + 1)) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hinterval, hprime, _, _, hrobust, hcutoff⟩ :=
      Finset.mem_filter.mp hp
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hinterval, hprime, hrobust⟩, ?_⟩
    intro hlow
    have hlower := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlow).1).2
    have habove : n / (J + 1) < p :=
      (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ J)).mpr (by
        simpa [Nat.mul_comm] using hcutoff)
    omega
  · intro hp
    obtain ⟨htop, hnotlow⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hinterval, hprime, hrobust⟩ := Finset.mem_filter.mp htop
    have habove : n / (J + 1) < p := by
      by_contra hnotabove
      apply hnotlow
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hinterval).1, Nat.le_of_not_gt hnotabove⟩,
        hprime, hrobust⟩
    have hcutoff : n < (J + 1) * p := by
      have h := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ J)).mp habove
      simpa [Nat.mul_comm] using h
    have hnot_support : p ∉ S := by
      intro hsupport
      have hdiv : p ∣ ∏ s ∈ S, s :=
        Finset.dvd_prod_of_mem (fun s : ℕ => s) hsupport
      exact (hprime.coprime_iff_not_dvd.mp hrobust.1) hdiv
    have hnot_two : p ≠ 2 := by
      intro htwo
      subst p
      omega
    exact Finset.mem_filter.mpr
      ⟨hinterval, hprime, hnot_two, hnot_support, hrobust, hcutoff⟩
theorem canonicalReserve_card_eq_robustPrimeTargets_sub
    (S : Finset ℕ) (b : ℕ → ℕ) (J n : ℕ)
    (hn : 2 * (J + 1) ≤ n) :
    (canonicalReserve S b n J).card =
      (robustPrimeTargets S b J n).card -
        (robustPrimeTargets S b J (n / (J + 1))).card := by
  classical
  have hsubset : robustPrimeTargets S b J (n / (J + 1)) ⊆
      robustPrimeTargets S b J n := by
    intro p hp
    obtain ⟨hinterval, hprime, hrobust⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hinterval).1,
        (Finset.mem_Icc.mp hinterval).2.trans (Nat.div_le_self n (J + 1))⟩,
      hprime, hrobust⟩
  rw [canonicalReserve_eq_robustPrimeTargets_sdiff S b J n hn,
    Finset.card_sdiff_of_subset hsubset]
theorem nat_div_cast_ratio_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((n / k : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds ((k : ℝ)⁻¹)) := by
  have hnonneg : 0 ≤ (k : ℝ)⁻¹ := by positivity
  have h := (tendsto_nat_floor_mul_div_atTop hnonneg).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  convert h using 1
  funext n
  congr 1
  rw [← Nat.floor_div_eq_div (K := ℝ) n k]
  congr 1
  rw [div_eq_mul_inv, mul_comm]
theorem nat_div_log_ratio_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.log ((n / k : ℕ) : ℝ) / Real.log (n : ℝ))
      atTop (nhds 1) := by
  have hratio := nat_div_cast_ratio_tendsto k hk
  have hinv : (k : ℝ)⁻¹ ≠ 0 := by positivity
  have hlog := hratio.log hinv
  have hden := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hzero := hlog.div_atTop hden
  have hone : Tendsto
      (fun n : ℕ => Real.log (((n / k : ℕ) : ℝ) / (n : ℝ)) /
        Real.log (n : ℝ) + 1)
      atTop (nhds 1) := by
    simpa using hzero.add (tendsto_const_nhds (x := (1 : ℝ)))
  apply hone.congr'
  filter_upwards [eventually_ge_atTop (max k 2)] with n hn
  have hnk : k ≤ n := (le_max_left k 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right k 2).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hqpos : (0 : ℝ) < (n / k : ℕ) := by
    exact_mod_cast Nat.div_pos hnk hk
  have hlogne : Real.log (n : ℝ) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one hnpos
    exact_mod_cast (by omega : n ≠ 1)
  rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hnpos)]
  field_simp
  ring
theorem nat_div_prime_scale_ratio_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto
      (fun n : ℕ =>
        (((n / k : ℕ) : ℝ) / Real.log ((n / k : ℕ) : ℝ)) /
          ((n : ℝ) / Real.log (n : ℝ)))
      atTop (nhds ((k : ℝ)⁻¹)) := by
  have hcast := nat_div_cast_ratio_tendsto k hk
  have hlog := nat_div_log_ratio_tendsto k hk
  have h := hcast.mul (hlog.inv₀ one_ne_zero)
  convert h using 1
  · funext n
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  · simp
theorem robustPrimeTargets_scaled_asymptotic (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ) (J k : ℕ)
    (hsupport : ∀ s ∈ S, 0 < s) (hk : 0 < k) :
    Tendsto
      (fun n : ℕ =>
        ((robustPrimeTargets S b J (n / k)).card : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop
      (nhds ((((robustResidues S b J).card : ℝ) /
        (((∏ s ∈ S, s).totient : ℕ) : ℝ)) * ((k : ℝ)⁻¹))) := by
  have hbase := ((robustPrimeTargets_asymptotic (hOMAStop1 := hOMAStop1)) S b J hsupport).comp
    (Nat.tendsto_div_const_atTop hk.ne')
  have hscaled := hbase.mul (nat_div_prime_scale_ratio_tendsto k hk)
  apply hscaled.congr'
  filter_upwards [eventually_ge_atTop (2 * k)] with n hn
  have hqge : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr hn
  have hqpos : (0 : ℝ) < (n / k : ℕ) := by
    exact_mod_cast (by omega : 0 < n / k)
  have hlogne : Real.log ((n / k : ℕ) : ℝ) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one hqpos
    exact_mod_cast (by omega : n / k ≠ 1)
  have hscale : (((n / k : ℕ) : ℝ) /
      Real.log ((n / k : ℕ) : ℝ)) ≠ 0 :=
    div_ne_zero (ne_of_gt hqpos) hlogne
  change
    (((robustPrimeTargets S b J (n / k)).card : ℝ) /
      (((n / k : ℕ) : ℝ) / Real.log ((n / k : ℕ) : ℝ))) *
        ((((n / k : ℕ) : ℝ) / Real.log ((n / k : ℕ) : ℝ)) /
          ((n : ℝ) / Real.log n)) =
      ((robustPrimeTargets S b J (n / k)).card : ℝ) /
        ((n : ℝ) / Real.log n)
  calc
    _ = ((((robustPrimeTargets S b J (n / k)).card : ℝ) /
      (((n / k : ℕ) : ℝ) / Real.log ((n / k : ℕ) : ℝ))) *
        (((n / k : ℕ) : ℝ) / Real.log ((n / k : ℕ) : ℝ))) /
          ((n : ℝ) / Real.log n) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hscale]
theorem canonicalReserve_asymptotic (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ)
    (hsupport : ∀ s ∈ S, 0 < s) :
    Tendsto
      (fun n : ℕ =>
        ((canonicalReserve S b n J).card : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop
      (nhds ((((robustResidues S b J).card : ℝ) /
        (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
          (1 - (((J + 1 : ℕ) : ℝ)⁻¹)))) := by
  classical
  have htop := (robustPrimeTargets_asymptotic (hOMAStop1 := hOMAStop1)) S b J hsupport
  have hbottom := (robustPrimeTargets_scaled_asymptotic (hOMAStop1 := hOMAStop1))
    S b J (J + 1) hsupport (Nat.zero_lt_succ J)
  have hsub := htop.sub hbottom
  have hlimit :
      (((robustResidues S b J).card : ℝ) /
        (((∏ s ∈ S, s).totient : ℕ) : ℝ)) -
          (((robustResidues S b J).card : ℝ) /
            (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
              (((J + 1 : ℕ) : ℝ)⁻¹) =
        (((robustResidues S b J).card : ℝ) /
          (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
            (1 - (((J + 1 : ℕ) : ℝ)⁻¹)) := by ring
  rw [← hlimit]
  apply hsub.congr'
  filter_upwards [eventually_ge_atTop (2 * (J + 1))] with n hn
  have hsubset : robustPrimeTargets S b J (n / (J + 1)) ⊆
      robustPrimeTargets S b J n := by
    intro p hp
    obtain ⟨hinterval, hprime, hrobust⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hinterval).1,
        (Finset.mem_Icc.mp hinterval).2.trans (Nat.div_le_self n (J + 1))⟩,
      hprime, hrobust⟩
  have hcard := canonicalReserve_card_eq_robustPrimeTargets_sub
    S b J n hn
  have hcast :
      ((canonicalReserve S b n J).card : ℝ) =
        ((robustPrimeTargets S b J n).card : ℝ) -
          ((robustPrimeTargets S b J (n / (J + 1))).card : ℝ) := by
    rw [hcard, Nat.cast_sub (Finset.card_le_card hsubset)]
  rw [hcast, sub_div]
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
noncomputable def manuscriptRobustDensity
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) : ℝ :=
  ((robustResidues S b J).card : ℝ) /
    (((∏ s ∈ S, s).totient : ℕ) : ℝ)
noncomputable def manuscriptReserveDensity
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) : ℝ :=
  manuscriptRobustDensity S b J *
    (1 - (((J + 1 : ℕ) : ℝ)⁻¹))
def actualManuscriptDegreeAtMost
    (S : Finset ℕ) (b : ℕ → ℕ) (J n : ℕ) (τ ell B : ℝ) : Prop :=
  (∀ x : ℕ,
    (((robustManuscriptEdges S b n J τ ell).filter
      fun e => e.1 = x).card : ℝ) ≤ B) ∧
  (∀ y : ℕ,
    (((robustManuscriptEdges S b n J τ ell).filter
      fun e => e.2.1 = y).card : ℝ) ≤ B) ∧
  (∀ z : ℕ,
    (((robustManuscriptEdges S b n J τ ell).filter
      fun e => e.2.2 = z).card : ℝ) ≤ B)
theorem manuscriptRobustDensity_nonneg
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) :
    0 ≤ manuscriptRobustDensity S b J := by
  unfold manuscriptRobustDensity
  positivity
theorem manuscriptReserveDensity_ge_tau_band
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ) (τ : ℝ)
    (hscale : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ) :
    manuscriptRobustDensity S b J * (1 - τ) ≤
      manuscriptReserveDensity S b J := by
  have hpositive : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.zero_lt_succ J
  have hinverse : (((J + 1 : ℕ) : ℝ)⁻¹) ≤ τ := by
    rw [inv_eq_one_div, div_le_iff₀ hpositive]
    simpa [mul_comm] using hscale
  unfold manuscriptReserveDensity
  exact mul_le_mul_of_nonneg_left (by linarith)
    (manuscriptRobustDensity_nonneg S b J)
theorem actualManuscriptScalarData_of_pointwise_analytic_rates
    {S : Finset ℕ} {b : ℕ → ℕ} {J n : ℕ} {τ ell X Y A C κ : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 < C)
    (hdegree_scale : 1 ≤ C * Y)
    (hmatching_scale : 1 ≤ κ * X)
    (hmargin : 3 * C * κ ≤ A)
    (hedges : A * X * Y ≤ ((robustManuscriptEdges S b n J τ ell).card : ℝ))
    (hdegree : actualManuscriptDegreeAtMost S b J n τ ell (C * Y))
    (hdeficiency : ((deficiency n (initialAssignment S b) : ℕ) : ℝ) ≤
      ((canonicalReserve S b n J).card : ℝ) + κ * X) :
    Nonempty (ActualManuscriptScalarData S b J τ ell n) := by
  let D : ℕ := ⌊C * Y⌋₊
  let demand : ℕ := deficiency n (initialAssignment S b)
  let reserve : ℕ := (canonicalReserve S b n J).card
  let k : ℕ := max 1 (demand - reserve)
  have hDpositive : 0 < D := by
    dsimp [D]
    exact Nat.floor_pos.mpr hdegree_scale
  have hDupper : (D : ℝ) ≤ C * Y := by
    dsimp [D]
    exact Nat.floor_le (mul_nonneg hC.le hY)
  have hkpositive : 0 < k := by
    dsimp [k]
    omega
  have hdeficit : ((demand - reserve : ℕ) : ℝ) ≤ κ * X := by
    by_cases hcomparison : demand ≤ reserve
    · rw [Nat.sub_eq_zero_of_le hcomparison, Nat.cast_zero]
      linarith
    · have hreverse : reserve ≤ demand :=
        Nat.le_of_lt (Nat.lt_of_not_ge hcomparison)
      rw [Nat.cast_sub hreverse]
      dsimp [demand, reserve] at hdeficiency ⊢
      linarith
  have hkupper : (k : ℝ) ≤ κ * X := by
    dsimp [k]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hmatching_scale hdeficit
  have hmatching_nonnegative : 0 ≤ κ * X := by linarith
  have hedges_natural :
      3 * D * k ≤ (robustManuscriptEdges S b n J τ ell).card := by
    have hreal :
        ((3 * D * k : ℕ) : ℝ) ≤
          ((robustManuscriptEdges S b n J τ ell).card : ℝ) := by
      calc
        ((3 * D * k : ℕ) : ℝ) = 3 * (D : ℝ) * (k : ℝ) := by norm_num
        _ ≤ 3 * (C * Y) * (κ * X) := by gcongr
        _ = (3 * C * κ) * X * Y := by ring
        _ ≤ A * X * Y := by gcongr
        _ ≤ ((robustManuscriptEdges S b n J τ ell).card : ℝ) := hedges
    exact_mod_cast hreal
  rcases hdegree with ⟨hx, hy, hz⟩
  refine ⟨{
    degree := D
    requiredMatching := k
    degree_positive := hDpositive
    matching_positive := hkpositive
    degree_left := ?_
    degree_right := ?_
    degree_label := ?_
    enough_edges := hedges_natural
    reserve_surplus := ?_
  }⟩
  · intro x
    exact Nat.le_floor (hx x)
  · intro y
    exact Nat.le_floor (hy y)
  · intro z
    exact Nat.le_floor (hz z)
  · change demand ≤ reserve + k
    dsimp [k]
    omega
theorem eventually_logarithmic_scale_dominates_one
    (C : ℝ) (hC : 0 < C) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ C * ((n : ℝ) / (Real.log n) ^ j) := by
  have hzero : Tendsto
      (fun n : ℕ => (Real.log (n : ℝ)) ^ j / (n : ℝ))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop
        1 0 j (by norm_num)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbound := (tendsto_order.mp hzero).2 C hC
  filter_upwards [hbound, eventually_ge_atTop 2] with n hsmall hn
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hnpositive : (0 : ℝ) < n := by linarith
  have hpower : 0 < (Real.log (n : ℝ)) ^ j :=
    pow_pos (Real.log_pos hnreal) j
  have hcomparison : (Real.log (n : ℝ)) ^ j ≤ C * n :=
    le_of_lt ((div_lt_iff₀ hnpositive).mp hsmall)
  calc
    (1 : ℝ) ≤ (C * n) / (Real.log (n : ℝ)) ^ j := by
      apply (le_div_iff₀ hpower).mpr
      simpa using hcomparison
    _ = C * ((n : ℝ) / (Real.log n) ^ j) := by ring
theorem dense_support_strict_scalar_margin
    {δ τ t ρ : ℝ}
    (ht : 0 < t) (htsmall : t < 1)
    (hdensity : 1 - t / 10 < δ)
    (htau : τ < t / 10)
    (hreserve : δ * (1 - τ) ≤ ρ) :
    1 < ρ + δ * t := by
  have hδ : 0 < δ := by nlinarith
  have hfactor : 0 < 1 + 9 * t / 10 := by linarith
  have hlarger : 1 + 9 * t / 10 < 1 - τ + t := by linarith
  have hproduct :
      (1 - t / 10) * (1 + 9 * t / 10) < δ * (1 - τ + t) := by
    calc
      (1 - t / 10) * (1 + 9 * t / 10) <
          δ * (1 + 9 * t / 10) :=
        mul_lt_mul_of_pos_right hdensity hfactor
      _ < δ * (1 - τ + t) := mul_lt_mul_of_pos_left hlarger hδ
  have hpolynomial : 1 < (1 - t / 10) * (1 + 9 * t / 10) := by
    nlinarith [mul_pos ht (sub_pos.mpr htsmall)]
  nlinarith
theorem officialStatement_of_fixed_support_analytic_rate_margin (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ)
    (τ ell c C : ℝ)
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s)
    (htau : 0 < τ) (hell : 0 < ell)
    (hcutoff : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ)
    (hc : 0 < c) (hC : 0 < C)
    (hdensity : 0 < manuscriptRobustDensity S b J)
    (hedges : ∀ᶠ n : ℕ in atTop,
      c * manuscriptRobustDensity S b J * ell * (n : ℝ) ^ 2 /
          (Real.log n) ^ 3 ≤
        ((robustManuscriptEdges S b n J τ ell).card : ℝ))
    (hdegree : ∀ᶠ n : ℕ in atTop,
      actualManuscriptDegreeAtMost S b J n τ ell
        (C * n / (Real.log n) ^ 2))
    (hdeficiency_upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((deficiency n (initialAssignment S b) : ℕ) : ℝ) /
          ((n : ℝ) / Real.log n) ≤ 1 + ε)
    (hmargin : 1 < manuscriptReserveDensity S b J +
      (c * manuscriptRobustDensity S b J * ell) / (3 * C)) :
    OfficialStatement := by
  let A : ℝ := c * manuscriptRobustDensity S b J * ell
  let κ : ℝ := A / (3 * C)
  let ρ : ℝ := manuscriptReserveDensity S b J
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hκ : 0 < κ := by
    dsimp [κ]
    positivity
  have hgap : 0 < κ - (1 - ρ) := by
    dsimp [κ, A, ρ]
    linarith
  let ε : ℝ := (κ - (1 - ρ)) / 3
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hreserve_limit : Tendsto
      (fun n : ℕ =>
        ((canonicalReserve S b n J).card : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop (nhds ρ) := by
    dsimp [ρ]
    simpa [manuscriptRobustDensity, manuscriptReserveDensity] using
      (canonicalReserve_asymptotic (hOMAStop1 := hOMAStop1)) S b J
        (fun s hs => (hsupport s hs).1.pos)
  have hreserve_lower : ∀ᶠ n : ℕ in atTop,
      ρ - ε < ((canonicalReserve S b n J).card : ℝ) /
        ((n : ℝ) / Real.log n) :=
    (tendsto_order.mp hreserve_limit).1 _ (sub_lt_self _ hε)
  have hdeficiency := hdeficiency_upper ε hε
  have hdegree_scale := eventually_logarithmic_scale_dominates_one C hC 2
  have hmatching_scale := eventually_logarithmic_scale_dominates_one κ hκ 1
  apply officialStatement_of_eventual_actual_manuscript_scalar_data
    S b J τ ell hsupport htau hcutoff
  filter_upwards [hedges, hdegree, hdeficiency, hreserve_lower,
    hdegree_scale, hmatching_scale, eventually_ge_atTop 2]
      with n hnedge hndegree hndeficiency hnreserve hnD hnk hn
  let X : ℝ := (n : ℝ) / Real.log n
  let Y : ℝ := (n : ℝ) / (Real.log n) ^ 2
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
  have hXpositive : 0 < X := by
    dsimp [X]
    positivity
  have hYpositive : 0 < Y := by
    dsimp [Y]
    positivity
  have hDscale : 1 ≤ C * Y := by
    simpa [Y] using hnD
  have hkscale : 1 ≤ κ * X := by
    simpa [X] using hnk
  have hmargin_exact : 3 * C * κ ≤ A := by
    have hnonzero : 3 * C ≠ 0 := by positivity
    have hequality : 3 * C * κ = A := by
      dsimp [κ]
      field_simp
    exact hequality.le
  have hdegree_actual :
      actualManuscriptDegreeAtMost S b J n τ ell (C * Y) := by
    simpa [Y, div_eq_mul_inv, mul_assoc] using hndegree
  have hedge_identity :
      A * X * Y =
        c * manuscriptRobustDensity S b J * ell * (n : ℝ) ^ 2 /
          (Real.log n) ^ 3 := by
    dsimp [A, X, Y]
    field_simp
  have hedge_actual :
      A * X * Y ≤ ((robustManuscriptEdges S b n J τ ell).card : ℝ) := by
    rw [hedge_identity]
    exact hnedge
  have hratio :
      (((deficiency n (initialAssignment S b) : ℕ) : ℝ) -
        ((canonicalReserve S b n J).card : ℝ)) / X < κ := by
    have hcombine :
        ((deficiency n (initialAssignment S b) : ℕ) : ℝ) / X -
          ((canonicalReserve S b n J).card : ℝ) / X <
            1 - ρ + 2 * ε := by
      dsimp [X] at hndeficiency hnreserve ⊢
      linarith
    have hslack : 1 - ρ + 2 * ε < κ := by
      dsimp [ε]
      linarith
    rw [sub_div]
    exact hcombine.trans hslack
  have hdeficit_actual :
      ((deficiency n (initialAssignment S b) : ℕ) : ℝ) ≤
        ((canonicalReserve S b n J).card : ℝ) + κ * X := by
    have h := (div_lt_iff₀ hXpositive).mp hratio
    linarith
  exact actualManuscriptScalarData_of_pointwise_analytic_rates
    hXpositive.le hYpositive.le hC hDscale hkscale hmargin_exact
    hedge_actual hdegree_actual hdeficit_actual
theorem actual_manuscript_strict_margin_of_dense_support
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ)
    (τ ell c C : ℝ)
    (hc : 0 < c) (hell : 0 < ell) (hC : 0 < C)
    (hcutoff : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ)
    (htsmall : c * ell / (3 * C) < 1)
    (htau : τ < (c * ell / (3 * C)) / 10)
    (hdensity :
      1 - (c * ell / (3 * C)) / 10 < manuscriptRobustDensity S b J) :
    1 < manuscriptReserveDensity S b J +
      (c * manuscriptRobustDensity S b J * ell) / (3 * C) := by
  let t : ℝ := c * ell / (3 * C)
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hreserve := manuscriptReserveDensity_ge_tau_band S b J τ hcutoff
  have hstrict := dense_support_strict_scalar_margin
    (δ := manuscriptRobustDensity S b J)
    (τ := τ) (t := t) (ρ := manuscriptReserveDensity S b J)
    ht htsmall hdensity htau hreserve
  convert hstrict using 1
  dsimp [t]
  ring
theorem officialStatement_of_dense_support_analytic_rates (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ)
    (τ ell c C : ℝ)
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s)
    (htau_positive : 0 < τ) (hell : 0 < ell)
    (hcutoff : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ)
    (hc : 0 < c) (hC : 0 < C)
    (htsmall : c * ell / (3 * C) < 1)
    (htau : τ < (c * ell / (3 * C)) / 10)
    (hdensity :
      1 - (c * ell / (3 * C)) / 10 < manuscriptRobustDensity S b J)
    (hedges : ∀ᶠ n : ℕ in atTop,
      c * manuscriptRobustDensity S b J * ell * (n : ℝ) ^ 2 /
          (Real.log n) ^ 3 ≤
        ((robustManuscriptEdges S b n J τ ell).card : ℝ))
    (hdegree : ∀ᶠ n : ℕ in atTop,
      actualManuscriptDegreeAtMost S b J n τ ell
        (C * n / (Real.log n) ^ 2))
    (hdeficiency_upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((deficiency n (initialAssignment S b) : ℕ) : ℝ) /
          ((n : ℝ) / Real.log n) ≤ 1 + ε) :
    OfficialStatement := by
  have hdensity_positive : 0 < manuscriptRobustDensity S b J := by
    nlinarith
  exact (officialStatement_of_fixed_support_analytic_rate_margin (hOMAStop1 := hOMAStop1))
    S b J τ ell c C hsupport htau_positive hell hcutoff hc hC
    hdensity_positive hedges hdegree hdeficiency_upper
    (actual_manuscript_strict_margin_of_dense_support
      S b J τ ell c C hc hell hC hcutoff htsmall htau hdensity)
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
noncomputable def fixedDeficiencyPrimeStratum
    (S : Finset ℕ) (d r n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (n / (2 * d))).filter fun p =>
    p.Prime ∧ p % (∏ s ∈ S, s) = r % (∏ s ∈ S, s)
theorem fixedDeficiencyPrimeStratum_asymptotic (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (d r : ℕ)
    (hsupport : ∀ s ∈ S, 0 < s)
    (hdpos : 0 < d)
    (hcoprime : Nat.Coprime r (∏ s ∈ S, s)) :
    Tendsto
      (fun n : ℕ =>
        ((fixedDeficiencyPrimeStratum S d r n).card : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop
      (nhds ((1 / (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
        (((2 * d : ℕ) : ℝ)⁻¹))) := by
  let W := ∏ s ∈ S, s
  have hW : 0 < W := Finset.prod_pos hsupport
  have hcoeff : 0 < 2 * d := Nat.mul_pos (by norm_num) hdpos
  have hbase :=
    (hOMAStop1 W r hW hcoprime).comp
      (Nat.tendsto_div_const_atTop hcoeff.ne')
  have hscaled := hbase.mul (nat_div_prime_scale_ratio_tendsto (2 * d) hcoeff)
  apply hscaled.congr'
  filter_upwards [eventually_ge_atTop (2 * (2 * d))] with n hn
  have hqge : 2 ≤ n / (2 * d) :=
    (Nat.le_div_iff_mul_le hcoeff).mpr hn
  have hqpos : (0 : ℝ) < (n / (2 * d) : ℕ) := by
    exact_mod_cast (by omega : 0 < n / (2 * d))
  have hlogne : Real.log ((n / (2 * d) : ℕ) : ℝ) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one hqpos
    exact_mod_cast (by omega : n / (2 * d) ≠ 1)
  have hscale : (((n / (2 * d) : ℕ) : ℝ) /
      Real.log ((n / (2 * d) : ℕ) : ℝ)) ≠ 0 :=
    div_ne_zero (ne_of_gt hqpos) hlogne
  change
    ((((Finset.Icc 1 (n / (2 * d))).filter fun p =>
        p.Prime ∧ p % W = r % W).card : ℝ) /
      (((n / (2 * d) : ℕ) : ℝ) /
        Real.log ((n / (2 * d) : ℕ) : ℝ))) *
      ((((n / (2 * d) : ℕ) : ℝ) /
        Real.log ((n / (2 * d) : ℕ) : ℝ)) /
        ((n : ℝ) / Real.log n)) =
      ((fixedDeficiencyPrimeStratum S d r n).card : ℝ) /
        ((n : ℝ) / Real.log n)
  unfold fixedDeficiencyPrimeStratum
  change
    ((((Finset.Icc 1 (n / (2 * d))).filter fun p =>
        p.Prime ∧ p % W = r % W).card : ℝ) /
      (((n / (2 * d) : ℕ) : ℝ) /
        Real.log ((n / (2 * d) : ℕ) : ℝ))) *
      ((((n / (2 * d) : ℕ) : ℝ) /
        Real.log ((n / (2 * d) : ℕ) : ℝ)) /
        ((n : ℝ) / Real.log n)) =
      ((((Finset.Icc 1 (n / (2 * d))).filter fun p =>
        p.Prime ∧ p % W = r % W).card : ℝ)) /
        ((n : ℝ) / Real.log n)
  field_simp
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
def deficiencySmoothCoefficient (S : Finset ℕ) (c : ℕ) : Prop :=
  0 < c ∧ 2 ∣ c ∧
    ∀ p : ℕ, p.Prime → p ∣ c → p = 2 ∨ p ∈ S
noncomputable def smoothDeficiencyPrimeStratum
    (S : Finset ℕ) (c r n : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.Icc 1 (n / c)).filter fun p =>
    p.Prime ∧ p % (∏ s ∈ S, s) = r % (∏ s ∈ S, s)).erase 2
theorem initialAssignment_even_smooth_prime_coverage_general
    {S : Finset ℕ} {b : ℕ → ℕ} {n c p : ℕ}
    (hsmooth : deficiencySmoothCoefficient S c)
    (hprime : p.Prime)
    (hmiss : switchedHits S b (c * p) = 0) :
    coverage n (initialAssignment S b) (c * p) ≤ 1 := by
  have hsubset : coveredPrimes n (initialAssignment S b) (c * p) ⊆ {p} := by
    intro q hq
    obtain ⟨_, _, hqprime, hhit⟩ := mem_coveredPrimes_iff.mp hq
    have hqnotwo : q ≠ 2 := by
      intro heq
      subst q
      have htarget : (c * p) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hsmooth.2.1 p)
      change (initialAssignment S b 2) % 2 = (c * p) % 2 at hhit
      simp [initialAssignment, htarget] at hhit
    have hqnotS : q ∉ S := by
      intro hmem
      have haux : q ∈ S.filter (fun s => b s ≡ c * p [MOD s]) := by
        apply Finset.mem_filter.mpr
        refine ⟨hmem, ?_⟩
        simpa [initialAssignment, hqnotwo, hmem] using hhit
      have hpositive : 0 < switchedHits S b (c * p) :=
        Finset.card_pos.mpr ⟨q, haux⟩
      omega
    have hzero : initialAssignment S b q = 0 := by
      simp [initialAssignment, hqnotwo, hqnotS]
    have hdiv := (zero_class_hit_iff_dvd hzero).mp hhit
    rcases hqprime.dvd_mul.mp hdiv with hcore | hp
    · rcases hsmooth.2.2 q hqprime hcore with htwo | hsupport
      · exact False.elim (hqnotwo htwo)
      · exact False.elim (hqnotS hsupport)
    · have heq := (Nat.prime_dvd_prime_iff_eq hqprime hprime).mp hp
      simp [heq]
  change (coveredPrimes n (initialAssignment S b) (c * p)).card ≤ 1
  simpa using Finset.card_le_card hsubset
theorem smoothDeficiencyPrimeStratum_external
    {S : Finset ℕ} {c r n p : ℕ}
    (hcoprime : Nat.Coprime r (∏ s ∈ S, s))
    (hp : p ∈ smoothDeficiencyPrimeStratum S c r n) :
    p ≠ 2 ∧ p ∉ S := by
  obtain ⟨hnotwo, hbase⟩ := Finset.mem_erase.mp hp
  have hprime := (Finset.mem_filter.mp hbase).2.1
  have hresidue := (Finset.mem_filter.mp hbase).2.2
  let W := ∏ s ∈ S, s
  have hp_coprime : Nat.Coprime p W := by
    change Nat.gcd p W = 1
    have hfirst : Nat.gcd p W = Nat.gcd (p % W) W := by
      rw [Nat.gcd_comm p W, Nat.gcd_rec]
    have hsecond : Nat.gcd r W = Nat.gcd (r % W) W := by
      rw [Nat.gcd_comm r W, Nat.gcd_rec]
    rw [hfirst, hresidue, ← hsecond]
    exact hcoprime
  refine ⟨hnotwo, ?_⟩
  intro hmem
  have hdiv : p ∣ W := Finset.dvd_prod_of_mem (fun s : ℕ => s) hmem
  exact (hprime.coprime_iff_not_dvd.mp hp_coprime) hdiv
theorem smoothDeficiencyPrimeStratum_switchedHits_zero
    {S : Finset ℕ} {b : ℕ → ℕ} {c r n p : ℕ}
    (hp : p ∈ smoothDeficiencyPrimeStratum S c r n)
    (hmiss : switchedHits S b (c * r) = 0) :
    switchedHits S b (c * p) = 0 := by
  have hresidue := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.2
  have hproduct : (c * p) % (∏ s ∈ S, s) =
      (c * r) % (∏ s ∈ S, s) := by
    calc
      (c * p) % (∏ s ∈ S, s) =
          (c % (∏ s ∈ S, s) * (p % (∏ s ∈ S, s))) %
            (∏ s ∈ S, s) := Nat.mul_mod c p _
      _ = (c % (∏ s ∈ S, s) * (r % (∏ s ∈ S, s))) %
            (∏ s ∈ S, s) := by rw [hresidue]
      _ = (c * r) % (∏ s ∈ S, s) := (Nat.mul_mod c r _).symm
  rw [switchedHits_eq_of_mod_product_eq hproduct, hmiss]
theorem smoothDeficiencyTarget_core_prime_injective
    {S : Finset ℕ} {c c' p p' : ℕ}
    (hsmooth' : deficiencySmoothCoefficient S c')
    (hp : p.Prime) (hp' : p'.Prime)
    (hpnotwo : p ≠ 2) (hpoutside : p ∉ S)
    (heq : c * p = c' * p') :
    c = c' ∧ p = p' := by
  have hdiv : p ∣ c' * p' := by
    rw [← heq]
    exact dvd_mul_left p c
  rcases hp.dvd_mul.mp hdiv with hcore | hprime
  · rcases hsmooth'.2.2 p hp hcore with htwo | hsupport
    · exact False.elim (hpnotwo htwo)
    · exact False.elim (hpoutside hsupport)
  · have hpequal := (Nat.prime_dvd_prime_iff_eq hp hp').mp hprime
    subst p'
    exact ⟨Nat.mul_right_cancel hp.pos heq, rfl⟩
theorem inverse_prime_counting_scale_tendsto_zero :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) / Real.log n))
      atTop (nhds 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop
    1 0 1 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  convert h using 1
  funext n
  simp [div_eq_mul_inv, mul_comm]
theorem smoothDeficiencyPrimeStratum_asymptotic (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (c r : ℕ)
    (hsupport : ∀ s ∈ S, 0 < s)
    (hsmooth : deficiencySmoothCoefficient S c)
    (hcoprime : Nat.Coprime r (∏ s ∈ S, s)) :
    Tendsto
      (fun n : ℕ =>
        ((smoothDeficiencyPrimeStratum S c r n).card : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop
      (nhds ((1 / (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
        ((c : ℝ)⁻¹))) := by
  have hceq : 2 * (c / 2) = c :=
    Nat.two_mul_div_two_of_even (even_iff_two_dvd.mpr hsmooth.2.1)
  have hcpos := hsmooth.1
  have hdpos : 0 < c / 2 := by omega
  have hbase := (fixedDeficiencyPrimeStratum_asymptotic (hOMAStop1 := hOMAStop1))
    S (c / 2) r hsupport hdpos hcoprime
  rw [hceq] at hbase
  by_cases htwo : 2 % (∏ s ∈ S, s) = r % (∏ s ∈ S, s)
  · have hsub := hbase.sub inverse_prime_counting_scale_tendsto_zero
    simp only [sub_zero] at hsub
    apply hsub.congr'
    filter_upwards [eventually_ge_atTop (2 * c)] with n hn
    have hbound : 2 ≤ n / c :=
      (Nat.le_div_iff_mul_le hsmooth.1).mpr (by simpa [Nat.mul_comm] using hn)
    have hmem : 2 ∈ fixedDeficiencyPrimeStratum S (c / 2) r n := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by norm_num, ?_⟩,
        Nat.prime_two, htwo⟩
      simpa [hceq] using hbound
    have hcard := Finset.card_erase_add_one hmem
    have hnat :
        (((fixedDeficiencyPrimeStratum S (c / 2) r n).erase 2).card : ℝ) + 1 =
          ((fixedDeficiencyPrimeStratum S (c / 2) r n).card : ℝ) := by
      exact_mod_cast hcard
    have herase : smoothDeficiencyPrimeStratum S c r n =
        (fixedDeficiencyPrimeStratum S (c / 2) r n).erase 2 := by
      unfold smoothDeficiencyPrimeStratum fixedDeficiencyPrimeStratum
      rw [hceq]
    rw [herase, ← sub_div]
    congr 1
    linarith
  · apply hbase.congr'
    filter_upwards [] with n
    have hnotmem : 2 ∉ fixedDeficiencyPrimeStratum S (c / 2) r n := by
      intro hmem
      exact htwo (Finset.mem_filter.mp hmem).2.2
    have herase : smoothDeficiencyPrimeStratum S c r n =
        (fixedDeficiencyPrimeStratum S (c / 2) r n).erase 2 := by
      unfold smoothDeficiencyPrimeStratum fixedDeficiencyPrimeStratum
      rw [hceq]
    rw [herase, Finset.erase_eq_self.mpr hnotmem]
def admissibleSmoothDeficiencyCore
    (S : Finset ℕ) (b : ℕ → ℕ) (v : ℕ × ℕ) : Prop :=
  deficiencySmoothCoefficient S v.1 ∧
    v.2 < ∏ s ∈ S, s ∧ Nat.Coprime v.2 (∏ s ∈ S, s) ∧
      switchedHits S b (v.1 * v.2) = 0
noncomputable def smoothDeficiencyTargets
    (S : Finset ℕ) (c r n : ℕ) : Finset ℕ := by
  classical
  exact (smoothDeficiencyPrimeStratum S c r n).image fun p => c * p
theorem smoothDeficiencyTargets_card (S : Finset ℕ) (c r n : ℕ)
    (hc : 0 < c) :
    (smoothDeficiencyTargets S c r n).card =
      (smoothDeficiencyPrimeStratum S c r n).card := by
  unfold smoothDeficiencyTargets
  exact Finset.card_image_of_injective _
    (fun p q h => Nat.mul_left_cancel hc h)
theorem smoothDeficiencyTargets_disjoint
    {S : Finset ℕ} {c c' r r' n : ℕ}
    (hsmooth' : deficiencySmoothCoefficient S c')
    (hr : r < ∏ s ∈ S, s) (hr' : r' < ∏ s ∈ S, s)
    (hcoprime : Nat.Coprime r (∏ s ∈ S, s))
    (hne : (c, r) ≠ (c', r')) :
    Disjoint (smoothDeficiencyTargets S c r n)
      (smoothDeficiencyTargets S c' r' n) := by
  classical
  apply Finset.disjoint_left.mpr
  intro m hm hm'
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hm
  obtain ⟨p', hp', heq'⟩ := Finset.mem_image.mp hm'
  have htarget : c * p = c' * p' := heq.trans heq'.symm
  have hpprime := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.1
  have hp'prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hp').2).2.1
  obtain ⟨hpnotwo, hpoutside⟩ := smoothDeficiencyPrimeStratum_external hcoprime hp
  obtain ⟨hceq, hpeq⟩ := smoothDeficiencyTarget_core_prime_injective
    hsmooth' hpprime hp'prime hpnotwo hpoutside htarget
  have hres := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.2
  have hres' := (Finset.mem_filter.mp (Finset.mem_erase.mp hp').2).2.2
  have hr_eq : r = r' := by
    calc
      r = r % (∏ s ∈ S, s) := (Nat.mod_eq_of_lt hr).symm
      _ = p % (∏ s ∈ S, s) := hres.symm
      _ = p' % (∏ s ∈ S, s) := by rw [hpeq]
      _ = r' % (∏ s ∈ S, s) := hres'
      _ = r' := Nat.mod_eq_of_lt hr'
  exact hne (Prod.ext hceq hr_eq)
theorem finiteSmoothDeficiencyFamily_card_le_initial_deficiency
    (S : Finset ℕ) (b : ℕ → ℕ) (F : Finset (ℕ × ℕ)) (n : ℕ)
    (hfamily : ∀ v ∈ F, admissibleSmoothDeficiencyCore S b v) :
    (∑ v ∈ F, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) ≤
      deficiency n (initialAssignment S b) := by
  classical
  let target : (ℕ × ℕ) → Finset ℕ :=
    fun v => smoothDeficiencyTargets S v.1 v.2 n
  let union := F.biUnion target
  have hdisjoint : (↑F : Set (ℕ × ℕ)).PairwiseDisjoint target := by
    intro v hv v' hv' hne
    obtain ⟨_, hr, hcoprime, _⟩ := hfamily v hv
    obtain ⟨hsmooth', hr', _, _⟩ := hfamily v' hv'
    exact smoothDeficiencyTargets_disjoint hsmooth' hr hr' hcoprime hne
  have hsubset : union ⊆ Finset.Icc 1 n := by
    intro m hm
    obtain ⟨v, hv, hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hm
    have hcoeff := (hfamily v hv).1.1
    have hinterval :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1
    have hppos := (Finset.mem_Icc.mp hinterval).1
    have hpbound := (Finset.mem_Icc.mp hinterval).2
    subst m
    apply Finset.mem_Icc.mpr
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr
        (ne_of_gt (Nat.mul_pos hcoeff (by omega)))
    · have hbound := (Nat.le_div_iff_mul_le hcoeff).mp hpbound
      simpa [Nat.mul_comm] using hbound
  have hcard : union.card =
      ∑ v ∈ F, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card := by
    rw [Finset.card_biUnion hdisjoint]
    apply Finset.sum_congr rfl
    intro v hv
    exact smoothDeficiencyTargets_card S v.1 v.2 n (hfamily v hv).1.1
  calc
    (∑ v ∈ F, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) =
        union.card := hcard.symm
    _ = ∑ m ∈ union, 1 := Finset.card_eq_sum_ones union
    _ ≤ ∑ m ∈ union,
        (2 - coverage n (initialAssignment S b) m) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨v, hv, hm⟩ := Finset.mem_biUnion.mp hm
          obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hm
          obtain ⟨hsmooth, _, _, hmiss⟩ := hfamily v hv
          have hprime :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.1
          subst m
          have hzero := smoothDeficiencyPrimeStratum_switchedHits_zero hp hmiss
          have hdef := initialAssignment_even_smooth_prime_coverage_general
            (n := n) hsmooth hprime hzero
          omega
    _ ≤ ∑ m ∈ Finset.Icc 1 n,
        (2 - coverage n (initialAssignment S b) m) :=
          Finset.sum_le_sum_of_subset hsubset
    _ = deficiency n (initialAssignment S b) := rfl
theorem finiteSmoothDeficiencyFamily_asymptotic (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ) (F : Finset (ℕ × ℕ))
    (hsupport : ∀ s ∈ S, s.Prime)
    (hfamily : ∀ v ∈ F, admissibleSmoothDeficiencyCore S b v) :
    Tendsto
      (fun n : ℕ =>
        ((∑ v ∈ F, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop
      (nhds (∑ v ∈ F,
        (1 / (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
          ((v.1 : ℝ)⁻¹))) := by
  have hsum := tendsto_finsetSum F (fun v hv =>
    (smoothDeficiencyPrimeStratum_asymptotic (hOMAStop1 := hOMAStop1)) S v.1 v.2
      (fun s hs => (hsupport s hs).pos)
      (hfamily v hv).1 (hfamily v hv).2.2.1)
  convert hsum using 1
  funext n
  simp [Finset.sum_div]
theorem initial_deficiency_eventual_lower_bound_of_finite_smooth_family (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ) (F : Finset (ℕ × ℕ))
    (hsupport : ∀ s ∈ S, s.Prime)
    (hfamily : ∀ v ∈ F, admissibleSmoothDeficiencyCore S b v)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ v ∈ F,
        (1 / (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
          ((v.1 : ℝ)⁻¹)) - ε ≤
        (deficiency n (initialAssignment S b) : ℝ) /
          ((n : ℝ) / Real.log n) := by
  have hasymptotic := (finiteSmoothDeficiencyFamily_asymptotic (hOMAStop1 := hOMAStop1))
    S b F hsupport hfamily
  have hbelow : ∀ᶠ n : ℕ in atTop,
      (∑ v ∈ F,
        (1 / (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
          ((v.1 : ℝ)⁻¹)) - ε <
        ((∑ v ∈ F, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
          ((n : ℝ) / Real.log n) :=
    (tendsto_order.mp hasymptotic).1 _ (sub_lt_self _ hε)
  filter_upwards [hbelow, eventually_ge_atTop 2] with n hn_lower hn
  have hn_real : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : 1 < n)
  have hden : 0 < (n : ℝ) / Real.log n :=
    div_pos (by exact_mod_cast (by omega : 0 < n)) (Real.log_pos hn_real)
  have hcard := finiteSmoothDeficiencyFamily_card_le_initial_deficiency
    S b F n hfamily
  have hcard_real :
      ((∑ v ∈ F, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) ≤
        (deficiency n (initialAssignment S b) : ℝ) := by
    exact_mod_cast hcard
  exact (le_of_lt hn_lower).trans
    ((div_le_div_iff_of_pos_right hden).mpr hcard_real)
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
theorem dyadic_deficiency_coefficient_tsum :
    (∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1)) = 1 := by
  calc
    (∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1)) =
        (∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k) * ((2 : ℝ)⁻¹) := by
          simp_rw [pow_succ]
          exact tsum_mul_right
    _ = 1 := by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
theorem smooth_prime_power_coefficient_tsum (s : ℕ) (hs : 1 < s) :
    (∑' e : ℕ, ((s : ℝ)⁻¹) ^ (e + 1)) = ((s : ℝ) - 1)⁻¹ := by
  have hs_real : (1 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_trans (by norm_num) hs_real
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hs_sub_ne : (s : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hs_real)
  calc
    (∑' e : ℕ, ((s : ℝ)⁻¹) ^ (e + 1)) =
        (∑' e : ℕ, ((s : ℝ)⁻¹) ^ e) * (s : ℝ)⁻¹ := by
          simp_rw [pow_succ]
          exact tsum_mul_right
    _ = (1 - (s : ℝ)⁻¹)⁻¹ * (s : ℝ)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by positivity) ((inv_lt_one₀ hs_pos).mpr hs_real)]
    _ = ((s : ℝ) - 1)⁻¹ := by
          field_simp
theorem deficiency_local_selector_eq_one (s : ℕ) (hs : 1 < s) :
    ((s : ℝ) - 2) / ((s : ℝ) - 1) +
      (∑' e : ℕ, ((s : ℝ)⁻¹) ^ (e + 1)) = 1 := by
  have hs_real : (1 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs_sub_ne : (s : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hs_real)
  rw [smooth_prime_power_coefficient_tsum s hs]
  field_simp
  ring
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
noncomputable def truncatedDyadicDeficiencyCoefficient (E : ℕ) : ℝ :=
  ∑ k ∈ Finset.range E, ((2 : ℝ)⁻¹) ^ (k + 1)
noncomputable def truncatedSmoothDeficiencySelector (s E : ℕ) : ℝ :=
  ((s : ℝ) - 2) / ((s : ℝ) - 1) +
    ∑ e ∈ Finset.range E, ((s : ℝ)⁻¹) ^ (e + 1)
noncomputable def truncatedInitialDeficiencyCoefficient
    (S : Finset ℕ) (E : ℕ) : ℝ :=
  truncatedDyadicDeficiencyCoefficient E *
    ∏ s ∈ S, truncatedSmoothDeficiencySelector s E
theorem truncated_dyadic_deficiency_coefficient_tendsto :
    Tendsto truncatedDyadicDeficiencyCoefficient atTop (nhds 1) := by
  have hbase : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hshift : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k + 1)) := by
    simpa [pow_succ] using hbase.mul_right ((2 : ℝ)⁻¹)
  have hlimit := hshift.hasSum.tendsto_sum_nat
  rw [dyadic_deficiency_coefficient_tsum] at hlimit
  exact hlimit
theorem truncated_smooth_deficiency_selector_tendsto (s : ℕ) (hs : 1 < s) :
    Tendsto (truncatedSmoothDeficiencySelector s) atTop (nhds 1) := by
  have hsreal : (1 : ℝ) < s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := by linarith
  have hbase : Summable (fun e : ℕ => ((s : ℝ)⁻¹) ^ e) :=
    summable_geometric_of_lt_one (by positivity) ((inv_lt_one₀ hspos).mpr hsreal)
  have hshift : Summable (fun e : ℕ => ((s : ℝ)⁻¹) ^ (e + 1)) := by
    simpa [pow_succ] using hbase.mul_right ((s : ℝ)⁻¹)
  have hlimit := hshift.hasSum.tendsto_sum_nat
  rw [smooth_prime_power_coefficient_tsum s hs] at hlimit
  have hselector :
      Tendsto (fun E : ℕ => ((s : ℝ) - 2) / ((s : ℝ) - 1) +
        ∑ e ∈ Finset.range E, ((s : ℝ)⁻¹) ^ (e + 1)) atTop
        (nhds (((s : ℝ) - 2) / ((s : ℝ) - 1) + ((s : ℝ) - 1)⁻¹)) :=
    tendsto_const_nhds.add hlimit
  have hone : ((s : ℝ) - 2) / ((s : ℝ) - 1) + ((s : ℝ) - 1)⁻¹ = 1 := by
    have hnormalized := deficiency_local_selector_eq_one s hs
    rw [smooth_prime_power_coefficient_tsum s hs] at hnormalized
    exact hnormalized
  rw [hone] at hselector
  exact hselector
theorem truncated_initial_deficiency_coefficient_tendsto (S : Finset ℕ)
    (hS : ∀ s ∈ S, 1 < s) :
    Tendsto (truncatedInitialDeficiencyCoefficient S) atTop (nhds 1) := by
  have hproduct := tendsto_finsetProd S fun s hs =>
    truncated_smooth_deficiency_selector_tendsto s (hS s hs)
  have hcombined := truncated_dyadic_deficiency_coefficient_tendsto.mul hproduct
  change Tendsto
    (fun E => truncatedDyadicDeficiencyCoefficient E *
      ∏ s ∈ S, truncatedSmoothDeficiencySelector s E) atTop (nhds 1)
  simpa using hcombined
theorem exists_truncated_initial_deficiency_coefficient_gt (S : Finset ℕ)
    (hS : ∀ s ∈ S, 1 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ℕ, 1 - ε < truncatedInitialDeficiencyCoefficient S E := by
  have hevent : ∀ᶠ E : ℕ in atTop,
      1 - ε < truncatedInitialDeficiencyCoefficient S E :=
    (tendsto_order.mp (truncated_initial_deficiency_coefficient_tendsto S hS)).1
      (1 - ε) (by linarith)
  obtain ⟨E, hE⟩ := eventually_atTop.mp hevent
  exact ⟨E, hE E (le_refl E)⟩
theorem initial_deficiency_eventual_one_lower_of_finite_family_approximation (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ s ∈ S, s.Prime)
    (happrox : ∀ δ : ℝ, 0 < δ →
      ∃ F : Finset (ℕ × ℕ),
        (∀ v ∈ F, admissibleSmoothDeficiencyCore S b v) ∧
          1 - δ < ∑ v ∈ F,
            (1 / (((∏ s ∈ S, s).totient : ℕ) : ℝ)) * ((v.1 : ℝ)⁻¹))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ (deficiency n (initialAssignment S b) : ℝ) /
        ((n : ℝ) / Real.log n) := by
  obtain ⟨F, hfamily, hweight⟩ := happrox (ε / 2) (by linarith)
  have hfinite := (initial_deficiency_eventual_lower_bound_of_finite_smooth_family (hOMAStop1 := hOMAStop1))
    S b F hsupport hfamily (ε / 2) (by linarith)
  filter_upwards [hfinite] with n hn
  linarith
theorem initial_deficiency_eventual_one_lower_of_rectangular_realization (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ s ∈ S, s.Prime)
    (hrectangle : ∀ E : ℕ, ∃ F : Finset (ℕ × ℕ),
      (∀ v ∈ F, admissibleSmoothDeficiencyCore S b v) ∧
        (∑ v ∈ F,
          (1 / (((∏ s ∈ S, s).totient : ℕ) : ℝ)) * ((v.1 : ℝ)⁻¹)) =
          truncatedInitialDeficiencyCoefficient S E)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ (deficiency n (initialAssignment S b) : ℝ) /
        ((n : ℝ) / Real.log n) := by
  apply (initial_deficiency_eventual_one_lower_of_finite_family_approximation (hOMAStop1 := hOMAStop1))
    S b hsupport _ ε hε
  intro δ hδ
  obtain ⟨E, hE⟩ := exists_truncated_initial_deficiency_coefficient_gt S
    (fun s hs => (hsupport s hs).one_lt) hδ
  obtain ⟨F, hfamily, hweight⟩ := hrectangle E
  exact ⟨F, hfamily, hweight.symm ▸ hE⟩
end Erdos689
end

section
open Finset
open scoped BigOperators
namespace Erdos689
section FiniteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def noHitVectors (U : ι → Finset ℕ) (a : ι → ℕ) :
    Finset (ι → ℕ) :=
  Fintype.piFinset fun i => (U i).erase (a i)
noncomputable def oneHitVectors (U : ι → Finset ℕ) (a : ι → ℕ) (i : ι) :
    Finset (ι → ℕ) :=
  Fintype.piFinset
    (Function.update (fun j => (U j).erase (a j)) i {a i})
theorem no_hit_vectors_card (U : ι → Finset ℕ) (a : ι → ℕ)
    (ha : ∀ i, a i ∈ U i) :
    (noHitVectors U a).card = ∏ i : ι, ((U i).card - 1) := by
  classical
  rw [noHitVectors, Fintype.card_piFinset]
  apply Fintype.prod_congr
  intro i
  exact Finset.card_erase_of_mem (ha i)
theorem one_hit_vectors_card (U : ι → Finset ℕ) (a : ι → ℕ)
    (ha : ∀ i, a i ∈ U i) (i : ι) :
    (oneHitVectors U a i).card =
      ∏ j ∈ (Finset.univ.erase i), ((U j).card - 1) := by
  classical
  rw [oneHitVectors, Fintype.card_piFinset]
  calc
    (∏ j : ι, (Function.update (fun k => (U k).erase (a k)) i {a i} j).card) =
        ∏ j : ι,
          Function.update (fun k => ((U k).erase (a k)).card) i 1 j := by
            apply Fintype.prod_congr
            intro j
            by_cases hji : j = i <;> simp [hji]
    _ = ∏ j ∈ (Finset.univ.erase i), ((U j).card - 1) := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp only [one_mul, Finset.sdiff_singleton_eq_erase]
      apply Finset.prod_congr rfl
      intro j hj
      exact Finset.card_erase_of_mem (ha j)
theorem low_hit_vectors_subset (U : ι → Finset ℕ) (a : ι → ℕ) :
    (Fintype.piFinset U).filter
        (fun f => ((Finset.univ.filter fun i : ι => f i = a i).card < 2)) ⊆
      noHitVectors U a ∪ Finset.univ.biUnion (oneHitVectors U a) := by
  classical
  intro f hf
  have hU : ∀ i, f i ∈ U i := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1
  have hcard : (Finset.univ.filter fun i : ι => f i = a i).card ≤ 1 :=
    Nat.lt_succ_iff.mp (Finset.mem_filter.mp hf).2
  by_cases hhit : ∃ i : ι, f i = a i
  · obtain ⟨i, hi⟩ := hhit
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hji : j = i
    · subst j
      simpa using hi
    · have hne : f j ≠ a j := by
        intro hj
        apply hji
        apply (Finset.card_le_one.mp hcard) j
        · simp [hj]
        · simp [hi]
      simp [hji, hne, hU j]
  · apply Finset.mem_union_left
    apply Fintype.mem_piFinset.mpr
    intro i
    have hne : f i ≠ a i := fun hi => hhit ⟨i, hi⟩
    simp [hne, hU i]
theorem low_hit_vectors_card_le (U : ι → Finset ℕ) (a : ι → ℕ)
    (ha : ∀ i, a i ∈ U i) :
    ((Fintype.piFinset U).filter
      (fun f => ((Finset.univ.filter fun i : ι => f i = a i).card < 2))).card ≤
      (∏ i : ι, ((U i).card - 1)) +
        ∑ i : ι, ∏ j ∈ (Finset.univ.erase i), ((U j).card - 1) := by
  calc
    _ ≤ (noHitVectors U a ∪ Finset.univ.biUnion (oneHitVectors U a)).card :=
      Finset.card_le_card (low_hit_vectors_subset U a)
    _ ≤ (noHitVectors U a).card +
        (Finset.univ.biUnion (oneHitVectors U a)).card :=
      Finset.card_union_le _ _
    _ ≤ (noHitVectors U a).card +
        ∑ i : ι, (oneHitVectors U a i).card := by
      exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ = _ := by
      rw [no_hit_vectors_card U a ha]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact one_hit_vectors_card U a ha i
theorem multi_offset_low_hit_vectors_card_le {κ : Type*} (T : Finset κ)
    (U : ι → Finset ℕ) (a : κ → ι → ℕ)
    (ha : ∀ j ∈ T, ∀ i, a j i ∈ U i) :
    ((Fintype.piFinset U).filter fun f =>
      ∃ j ∈ T, (Finset.univ.filter fun i : ι => f i = a j i).card < 2).card ≤
      T.card * ((∏ i : ι, ((U i).card - 1)) +
        ∑ i : ι, ∏ k ∈ (Finset.univ.erase i), ((U k).card - 1)) := by
  classical
  let B : κ → Finset (ι → ℕ) := fun j =>
    (Fintype.piFinset U).filter fun f =>
      (Finset.univ.filter fun i : ι => f i = a j i).card < 2
  have hsubset : ((Fintype.piFinset U).filter fun f =>
      ∃ j ∈ T, (Finset.univ.filter fun i : ι => f i = a j i).card < 2) ⊆
      T.biUnion B := by
    intro f hf
    obtain ⟨hfU, j, hjT, hj⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_biUnion.mpr
      ⟨j, hjT, Finset.mem_filter.mpr ⟨hfU, hj⟩⟩
  calc
    _ ≤ (T.biUnion B).card := Finset.card_le_card hsubset
    _ ≤ ∑ j ∈ T, (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ T, ((∏ i : ι, ((U i).card - 1)) +
        ∑ i : ι, ∏ k ∈ (Finset.univ.erase i), ((U k).card - 1)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact low_hit_vectors_card_le U (a j) (ha j hj)
    _ = _ := by simp
theorem prime_unit_vector_card (S : Finset ℕ) :
    (Fintype.piFinset fun p : {p : ℕ // p ∈ S} =>
      Finset.Ico 1 (p : ℕ)).card = ∏ p ∈ S, (p - 1) := by
  classical
  rw [Fintype.card_piFinset]
  simpa using (Finset.prod_coe_sort S (fun p : ℕ => p - 1))
noncomputable def primeOffsetBadVectors (S : Finset ℕ) (J : ℕ)
    (a : ℕ → {p : ℕ // p ∈ S} → ℕ) :
    Finset ({p : ℕ // p ∈ S} → ℕ) := by
  classical
  exact (Fintype.piFinset fun p : {p : ℕ // p ∈ S} => Finset.Ico 1 (p : ℕ)).filter
    fun f => ∃ j ∈ Finset.Icc 1 J,
      (Finset.univ.filter fun p : {p : ℕ // p ∈ S} => f p = a j p).card < 2
theorem prime_unit_multi_offset_low_hit_card_le (S : Finset ℕ) (J : ℕ)
    (a : ℕ → {p : ℕ // p ∈ S} → ℕ)
    (ha : ∀ j ∈ Finset.Icc 1 J, ∀ p : {p : ℕ // p ∈ S},
      a j p ∈ Finset.Ico 1 (p : ℕ)) :
    (primeOffsetBadVectors S J a).card ≤
      J * ((∏ p ∈ S, (p - 2)) +
        ∑ p : {p : ℕ // p ∈ S},
          ∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2)) := by
  classical
  have h := multi_offset_low_hit_vectors_card_le (Finset.Icc 1 J)
    (fun p : {p : ℕ // p ∈ S} => Finset.Ico 1 (p : ℕ)) a ha
  have hzero :
      (∏ p : {p : ℕ // p ∈ S}, ((Finset.Ico 1 (p : ℕ)).card - 1)) =
        ∏ p ∈ S, (p - 2) := by
    simpa [Nat.sub_sub] using (Finset.prod_coe_sort S (fun p : ℕ => p - 2))
  rw [hzero] at h
  simpa [primeOffsetBadVectors, Nat.sub_sub] using h
end FiniteProduct
end Erdos689
end

section
open Filter Finset
open scoped Topology BigOperators
namespace Erdos689
theorem prime_reciprocal_tail_not_summable (J : ℕ) :
    ¬ Summable (fun p : ℕ => if p.Prime ∧ J < p then (1 : ℝ) / p else 0) := by
  let f : ℕ → ℝ := {p : ℕ | p.Prime}.indicator (fun p => (1 : ℝ) / p)
  have htail : ¬ Summable ({p : ℕ | p ≤ J}ᶜ.indicator f) := by
    intro h
    have hsub : Summable (f ∘ Subtype.val : {p : ℕ // p ∈ {p : ℕ | p ≤ J}ᶜ} → ℝ) :=
      summable_subtype_iff_indicator.mpr h
    exact not_summable_one_div_on_primes
      ((Set.finite_le_nat J).summable_compl_iff.mp hsub)
  intro h
  apply htail
  convert h using 1
  funext p
  by_cases hp : p.Prime <;> by_cases hJ : J < p <;>
    simp [f, hp, hJ, not_le]
theorem prime_reciprocal_tail_partial_sums_tendsto (J : ℕ) :
    Tendsto (fun n : ℕ => ∑ p ∈ range n,
      if p.Prime ∧ J < p then (1 : ℝ) / p else 0) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg ?_).mp
  · exact prime_reciprocal_tail_not_summable J
  · intro p
    split <;> positivity
theorem exists_prime_support_reciprocal_sum_gt (J : ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ J < p) ∧
      C < ∑ p ∈ S, (1 : ℝ) / p := by
  obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp
    (prime_reciprocal_tail_partial_sums_tendsto J)) (C + 1)
  refine ⟨(range n).filter (fun p => p.Prime ∧ J < p), ?_, ?_⟩
  · intro p hp
    exact (mem_filter.mp hp).2
  · have hsum := hn n (le_refl n)
    simp only [sum_filter] at *
    linarith
theorem prime_support_reciprocal_le_shifted (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, (1 : ℝ) / p) ≤ ∑ p ∈ S, 1 / ((p : ℝ) - 1) := by
  apply sum_le_sum
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  exact one_div_le_one_div_of_le (by linarith) (by linarith)
theorem finite_one_sub_product_le_exp_neg_sum {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1) :
    ∏ i ∈ S, (1 - a i) ≤ Real.exp (-(∑ i ∈ S, a i)) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi
    exact sub_nonneg.mpr (ha i hi).2
  · intro i _
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a i)
theorem prime_support_product_le_exp_neg_shifted_sum (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))) ≤
      Real.exp (-(∑ p ∈ S, 1 / ((p : ℝ) - 1))) := by
  apply finite_one_sub_product_le_exp_neg_sum
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  constructor
  · exact div_nonneg (by norm_num) (by linarith)
  · apply (div_le_iff₀ (by linarith)).mpr
    linarith
theorem prime_support_second_shift_sum_le (S : Finset ℕ)
    (hS : ∀ p ∈ S, 3 < p) :
    (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)) ≤
      2 * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (hS p hp)
  calc
    (1 : ℝ) / ((p : ℝ) - 2) ≤ 2 / ((p : ℝ) - 1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      linarith
    _ = 2 * (1 / ((p : ℝ) - 1)) := by ring
theorem robust_support_exponential_error_tendsto (J : ℕ) :
    Tendsto (fun x : ℝ => (J : ℝ) * Real.exp (-x) * (1 + 2 * x))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h : Tendsto
      (fun x : ℝ => (J : ℝ) * (Real.exp (-x) + 2 * (x * Real.exp (-x))))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (h0.add (tendsto_const_nhds.mul h1))
  convert h using 1
  funext x
  ring
theorem exists_prime_support_robust_majorant_lt (J : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ max J 3 < p) ∧
      (J : ℝ) * (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))) *
        (1 + ∑ p ∈ S, 1 / ((p : ℝ) - 2)) < ε := by
  have hevent : ∀ᶠ x : ℝ in atTop,
      (J : ℝ) * Real.exp (-x) * (1 + 2 * x) < ε :=
    (robust_support_exponential_error_tendsto J).eventually (gt_mem_nhds hε)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hevent
  obtain ⟨S, hS, hlarge⟩ := exists_prime_support_reciprocal_sum_gt (max J 3) X
  refine ⟨S, hS, ?_⟩
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hthree : ∀ p ∈ S, 3 < p := by
    intro p hp
    exact lt_of_le_of_lt (le_max_right J 3) (hS p hp).2
  have hshift : X ≤ ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) :=
    le_trans hlarge.le (prime_support_reciprocal_le_shifted S hprime)
  have hprod := prime_support_product_le_exp_neg_shifted_sum S hprime
  have hsum := prime_support_second_shift_sum_le S hthree
  have htail : 0 ≤ 1 + ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2) := by
    apply add_nonneg (by norm_num)
    apply sum_nonneg
    intro p hp
    have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast hthree p hp
    exact div_nonneg (by norm_num) (by linarith)
  calc
    (J : ℝ) * (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))) *
        (1 + ∑ p ∈ S, 1 / ((p : ℝ) - 2))
      ≤ (J : ℝ) * Real.exp (-(∑ p ∈ S, 1 / ((p : ℝ) - 1))) *
        (1 + ∑ p ∈ S, 1 / ((p : ℝ) - 2)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg J)) htail
    _ ≤ (J : ℝ) * Real.exp (-(∑ p ∈ S, 1 / ((p : ℝ) - 1))) *
        (1 + 2 * ∑ p ∈ S, 1 / ((p : ℝ) - 1)) := by
          have hplus : (1 + ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)) ≤
              1 + 2 * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) := by
            linarith
          apply mul_le_mul_of_nonneg_left hplus
          positivity
    _ < ε := hX _ hshift
end Erdos689
end

section
open scoped BigOperators
namespace Erdos689
theorem prime_support_totient_product (S : Finset ℕ)
    (hsupport : ∀ s ∈ S, s.Prime) :
    (∏ s ∈ S, s).totient = ∏ s ∈ S, (s - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hnotmem ih =>
    have hp : p.Prime := hsupport p (by simp)
    have hrest : ∀ s ∈ T, s.Prime := by
      intro s hs
      exact hsupport s (by simp [hs])
    have hnotdiv : ¬ p ∣ ∏ s ∈ T, s := by
      intro hdiv
      obtain ⟨s, hs, hdvd⟩ :=
        (hp.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp hdiv
      have heq := (Nat.prime_dvd_prime_iff_eq hp (hrest s hs)).mp hdvd
      exact hnotmem (by simpa [heq] using hs)
    have hcoprime : p.Coprime (∏ s ∈ T, s) :=
      hp.coprime_iff_not_dvd.mpr hnotdiv
    rw [Finset.prod_insert hnotmem, Nat.totient_mul hcoprime,
      Nat.totient_prime hp, Finset.prod_insert hnotmem, ih hrest]
theorem prime_support_totient_real_product (S : Finset ℕ)
    (hsupport : ∀ s ∈ S, s.Prime) :
    (((∏ s ∈ S, s).totient : ℕ) : ℝ) =
      ∏ s ∈ S, ((s : ℝ) - 1) := by
  rw [prime_support_totient_product S hsupport]
  push_cast
  apply Finset.prod_congr rfl
  intro s hs
  simpa using Nat.cast_sub (R := ℝ) (hsupport s hs).one_le
end Erdos689
end

section
open Finset
open scoped BigOperators
namespace Erdos689
noncomputable def naturalUnitResidues (W : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range W).filter fun r => Nat.Coprime r W
theorem natural_unit_residues_card (W : ℕ) :
    (naturalUnitResidues W).card = W.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext r
  simp [naturalUnitResidues, Nat.coprime_comm]
theorem robust_residues_subset_natural_units (S : Finset ℕ) (b : ℕ → ℕ)
    (J : ℕ) :
    robustResidues S b J ⊆ naturalUnitResidues (∏ s ∈ S, s) := by
  classical
  intro r hr
  have h := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
theorem mem_nonrobust_unit_residues_iff (S : Finset ℕ) (b : ℕ → ℕ)
    (J r : ℕ) :
    r ∈ naturalUnitResidues (∏ s ∈ S, s) \ robustResidues S b J ↔
      r < (∏ s ∈ S, s) ∧ Nat.Coprime r (∏ s ∈ S, s) ∧
        ∃ j ∈ Finset.Icc 1 J, switchedHits S b (j * r) < 2 := by
  classical
  simp [naturalUnitResidues, robustResidues, robustResidue]
  constructor
  · rintro ⟨⟨hr, hcoprime⟩, hfailure⟩
    obtain ⟨j, hjone, hjJ, hjhit⟩ := hfailure hr hcoprime
    exact ⟨hr, hcoprime, j, ⟨hjone, hjJ⟩, hjhit⟩
  · rintro ⟨hr, hcoprime, j, ⟨hjone, hjJ⟩, hjhit⟩
    exact ⟨⟨hr, hcoprime⟩, fun _ _ => ⟨j, hjone, hjJ, hjhit⟩⟩
theorem robust_residues_complement_card_add (S : Finset ℕ) (b : ℕ → ℕ)
    (J : ℕ) :
    (naturalUnitResidues (∏ s ∈ S, s) \ robustResidues S b J).card +
        (robustResidues S b J).card = (∏ s ∈ S, s).totient := by
  calc
    _ = (naturalUnitResidues (∏ s ∈ S, s)).card :=
      Finset.card_sdiff_add_card_eq_card (robust_residues_subset_natural_units S b J)
    _ = _ := natural_unit_residues_card _
theorem prime_support_modEq_product (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (r r' : ℕ)
    (hlocal : ∀ p ∈ S, r ≡ r' [MOD p]) :
    r ≡ r' [MOD ∏ p ∈ S, p] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Nat.modEq_one
  | @insert p T hpnot ih =>
    have hp : p.Prime := hprime p (by simp)
    have hrest : ∀ q ∈ T, q.Prime := by
      intro q hq
      exact hprime q (by simp [hq])
    have hnotdiv : ¬ p ∣ ∏ q ∈ T, q := by
      intro hdiv
      obtain ⟨q, hq, hpq⟩ :=
        (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hdiv
      have heq := (Nat.prime_dvd_prime_iff_eq hp (hrest q hq)).mp hpq
      exact hpnot (by simpa [heq] using hq)
    have hcoprime : p.Coprime (∏ q ∈ T, q) :=
      hp.coprime_iff_not_dvd.mpr hnotdiv
    rw [Finset.prod_insert hpnot]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcoprime).mp
    exact ⟨hlocal p (by simp), ih hrest (fun q hq => hlocal q (by simp [hq]))⟩
theorem prime_support_residue_coordinate_injective (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) {r r' : ℕ}
    (hr : r < ∏ p ∈ S, p) (hr' : r' < ∏ p ∈ S, p)
    (hlocal : ∀ p ∈ S, r % p = r' % p) :
    r = r' := by
  have heq := prime_support_modEq_product S hprime r r' hlocal
  change r % (∏ p ∈ S, p) = r' % (∏ p ∈ S, p) at heq
  simpa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using heq
theorem prime_support_unit_coordinate_mem (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) {r p : ℕ}
    (hunit : Nat.Coprime r (∏ q ∈ S, q)) (hp : p ∈ S) :
    r % p ∈ Finset.Ico 1 p := by
  have hpp := hprime p hp
  have hdvd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
  have hcop : Nat.Coprime r p := hunit.coprime_dvd_right hdvd
  have hnot : ¬ p ∣ r := hpp.coprime_iff_not_dvd.mp hcop.symm
  have hnonzero : r % p ≠ 0 := by
    intro hzero
    exact hnot (Nat.dvd_of_mod_eq_zero hzero)
  exact Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hnonzero,
    Nat.mod_lt r hpp.pos⟩
theorem prime_coordinate_hit_unique {p j c r₁ r₂ : ℕ}
    (hcoprime : Nat.Coprime j p) (hr₁ : r₁ < p) (hr₂ : r₂ < p)
    (h₁ : c ≡ j * r₁ [MOD p]) (h₂ : c ≡ j * r₂ [MOD p]) :
    r₁ = r₂ := by
  have hmul : j * r₁ ≡ j * r₂ [MOD p] := h₁.symm.trans h₂
  have heq : r₁ ≡ r₂ [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hcoprime.symm hmul
  change r₁ % p = r₂ % p at heq
  simpa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] using heq
theorem prime_coordinate_hit_exists_unique (p j c : ℕ) (hp : p.Prime)
    (hj : Nat.Coprime j p) (hc : Nat.Coprime c p) :
    ∃! r : ℕ, r ∈ Finset.Ico 1 p ∧ c ≡ j * r [MOD p] := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let ju : (ZMod p)ˣ := ZMod.unitOfCoprime j hj
  let cu : (ZMod p)ˣ := ZMod.unitOfCoprime c hc
  let ru : (ZMod p)ˣ := ju⁻¹ * cu
  let r : ℕ := (ru : ZMod p).val
  have hrcop : Nat.Coprime r p := ZMod.val_coe_unit_coprime ru
  have hrne : r ≠ 0 := by
    intro hzero
    have hpone : p = 1 := by simpa [hzero] using hrcop
    exact hp.ne_one hpone
  have hrmem : r ∈ Finset.Ico 1 p :=
    Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hrne, (ru : ZMod p).val_lt⟩
  have hunit : ju * ru = cu := by simp [ru]
  have hcast := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hunit
  have hmod : c ≡ j * r [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff c (j * r) p).mp
    simpa [ju, cu, r, ZMod.coe_unitOfCoprime, Nat.cast_mul] using hcast.symm
  refine ⟨r, ⟨hrmem, hmod⟩, ?_⟩
  intro r' hr'
  exact prime_coordinate_hit_unique hj (Finset.mem_Ico.mp hr'.1).2
    (Finset.mem_Ico.mp hrmem).2 hr'.2 hmod
noncomputable def designatedPrimeHit (p j c : ℕ) : ℕ :=
  if h : p.Prime ∧ Nat.Coprime j p ∧ Nat.Coprime c p then
    Classical.choose (prime_coordinate_hit_exists_unique p j c h.1 h.2.1 h.2.2)
  else 0
theorem designated_prime_hit_spec (p j c : ℕ) (hp : p.Prime)
    (hj : Nat.Coprime j p) (hc : Nat.Coprime c p) :
    designatedPrimeHit p j c ∈ Finset.Ico 1 p ∧
      c ≡ j * designatedPrimeHit p j c [MOD p] := by
  unfold designatedPrimeHit
  rw [dif_pos ⟨hp, hj, hc⟩]
  exact (Classical.choose_spec
    (prime_coordinate_hit_exists_unique p j c hp hj hc)).1
theorem actual_prime_hit_iff_coordinate_eq (p j c r : ℕ) (hp : p.Prime)
    (hj : Nat.Coprime j p) (hc : Nat.Coprime c p) :
    c ≡ j * r [MOD p] ↔ r % p = designatedPrimeHit p j c := by
  have hdesign := designated_prime_hit_spec p j c hp hj hc
  constructor
  · intro hhit
    have hmod : c ≡ j * (r % p) [MOD p] := by
      change c % p = (j * (r % p)) % p
      change c % p = (j * r) % p at hhit
      simpa [Nat.mul_mod] using hhit
    exact prime_coordinate_hit_unique hj (Nat.mod_lt r hp.pos)
      (Finset.mem_Ico.mp hdesign.1).2 hmod hdesign.2
  · intro heq
    have hmod : c ≡ j * (r % p) [MOD p] := by
      simpa [heq] using hdesign.2
    change c % p = (j * r) % p
    change c % p = (j * (r % p)) % p at hmod
    simpa [Nat.mul_mod] using hmod
theorem prime_offset_coprime (p j : ℕ) (hp : p.Prime)
    (hjpos : 0 < j) (hjlt : j < p) :
    Nat.Coprime j p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hjpos hjlt)).symm
theorem switched_hits_eq_designated_coordinate_count (S : Finset ℕ)
    (b : ℕ → ℕ) (J j r : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ J < p)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p)
    (hj : j ∈ Finset.Icc 1 J) :
    switchedHits S b (j * r) =
      (Finset.univ.filter fun p : {p : ℕ // p ∈ S} =>
        r % (p : ℕ) = designatedPrimeHit p j (b p)).card := by
  classical
  unfold switchedHits
  apply Finset.card_bij
    (fun p hp => (⟨p, (Finset.mem_filter.mp hp).1⟩ : {p : ℕ // p ∈ S}))
  · intro p hp
    obtain ⟨hpS, hhit⟩ := Finset.mem_filter.mp hp
    have hprime := (hsupport p hpS).1
    have hcoprime := prime_offset_coprime p j hprime
      (Finset.mem_Icc.mp hj).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (hsupport p hpS).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (actual_prime_hit_iff_coordinate_eq p j (b p) r hprime hcoprime
        (hb p hpS)).mp hhit⟩
  · intro p hp q hq heq
    exact congrArg Subtype.val heq
  · intro p hp
    have hcoord := (Finset.mem_filter.mp hp).2
    have hprime := (hsupport p p.2).1
    have hcoprime := prime_offset_coprime p j hprime
      (Finset.mem_Icc.mp hj).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (hsupport p p.2).2)
    refine ⟨p, Finset.mem_filter.mpr ⟨p.2, ?_⟩, ?_⟩
    · exact (actual_prime_hit_iff_coordinate_eq p j (b p) r hprime hcoprime
        (hb p p.2)).mpr hcoord
    · rfl
theorem actual_nonrobust_unit_residues_card_le (S : Finset ℕ)
    (b : ℕ → ℕ) (J : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ J < p)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    (naturalUnitResidues (∏ p ∈ S, p) \ robustResidues S b J).card ≤
      J * ((∏ p ∈ S, (p - 2)) +
        ∑ p : {p : ℕ // p ∈ S},
          ∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2)) := by
  classical
  let A := naturalUnitResidues (∏ p ∈ S, p) \ robustResidues S b J
  let coordinate : ℕ → ({p : ℕ // p ∈ S} → ℕ) :=
    fun r p => r % (p : ℕ)
  let designated : ℕ → {p : ℕ // p ∈ S} → ℕ :=
    fun j p => designatedPrimeHit p j (b p)
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (hsupport p hp).1
  have hdesign : ∀ j ∈ Finset.Icc 1 J,
      ∀ p : {p : ℕ // p ∈ S}, designated j p ∈ Finset.Ico 1 (p : ℕ) := by
    intro j hj p
    have hcoprime := prime_offset_coprime p j (hprime p p.2)
      (Finset.mem_Icc.mp hj).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (hsupport p p.2).2)
    exact (designated_prime_hit_spec p j (b p) (hprime p p.2)
      hcoprime (hb p p.2)).1
  have hinj : Set.InjOn coordinate (A : Set ℕ) := by
    intro r hr r' hr' heq
    have hrinfo := (mem_nonrobust_unit_residues_iff S b J r).mp hr
    have hrinfo' := (mem_nonrobust_unit_residues_iff S b J r').mp hr'
    apply prime_support_residue_coordinate_injective S hprime hrinfo.1 hrinfo'.1
    intro p hp
    exact congrFun heq ⟨p, hp⟩
  have himage : A.image coordinate ⊆ primeOffsetBadVectors S J designated := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    have hrinfo := (mem_nonrobust_unit_residues_iff S b J r).mp hr
    have hunitvector : coordinate r ∈
        Fintype.piFinset (fun p : {p : ℕ // p ∈ S} => Finset.Ico 1 (p : ℕ)) := by
      apply Fintype.mem_piFinset.mpr
      intro p
      exact prime_support_unit_coordinate_mem S hprime hrinfo.2.1 p.2
    have hbadvector : ∃ j ∈ Finset.Icc 1 J,
        (Finset.univ.filter fun p : {p : ℕ // p ∈ S} =>
          coordinate r p = designated j p).card < 2 := by
      obtain ⟨j, hj, hbad⟩ := hrinfo.2.2
      refine ⟨j, hj, ?_⟩
      rw [switched_hits_eq_designated_coordinate_count S b J j r
        hsupport hb hj] at hbad
      exact hbad
    have hmember : coordinate r ∈
        (Fintype.piFinset fun p : {p : ℕ // p ∈ S} => Finset.Ico 1 (p : ℕ)).filter
          (fun f => ∃ j ∈ Finset.Icc 1 J,
            (Finset.univ.filter fun p : {p : ℕ // p ∈ S} =>
              f p = designated j p).card < 2) := by
      simpa only [Finset.mem_filter] using And.intro hunitvector hbadvector
    simpa only [primeOffsetBadVectors] using hmember
  calc
    _ = (A.image coordinate).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (primeOffsetBadVectors S J designated).card := Finset.card_le_card himage
    _ ≤ _ := prime_unit_multi_offset_low_hit_card_le S J designated hdesign
theorem actual_robust_density_deficit_le (S : Finset ℕ)
    (b : ℕ → ℕ) (J : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ J < p)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    1 - ((robustResidues S b J).card : ℝ) /
          (((∏ p ∈ S, p).totient : ℕ) : ℝ) ≤
      (J : ℝ) *
        (((∏ p ∈ S, (p - 2)) +
          ∑ p : {p : ℕ // p ∈ S},
            ∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2) : ℕ) : ℝ) /
          (((∏ p ∈ S, p).totient : ℕ) : ℝ) := by
  have hpositive : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hsupport p hp).1.pos
  have htotient : (0 : ℝ) < (((∏ p ∈ S, p).totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hpositive
  have hpartition := robust_residues_complement_card_add S b J
  have hpartition_real :
      (((naturalUnitResidues (∏ p ∈ S, p) \ robustResidues S b J).card : ℕ) : ℝ) +
        (((robustResidues S b J).card : ℕ) : ℝ) =
          (((∏ p ∈ S, p).totient : ℕ) : ℝ) := by
    exact_mod_cast hpartition
  have hbad := actual_nonrobust_unit_residues_card_le S b J hsupport hb
  calc
    1 - ((robustResidues S b J).card : ℝ) /
          (((∏ p ∈ S, p).totient : ℕ) : ℝ) =
        ((naturalUnitResidues (∏ p ∈ S, p) \ robustResidues S b J).card : ℝ) /
          (((∏ p ∈ S, p).totient : ℕ) : ℝ) := by
            field_simp
            linarith
    _ ≤ ((J * ((∏ p ∈ S, (p - 2)) +
        ∑ p : {p : ℕ // p ∈ S},
          ∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2)) : ℕ) : ℝ) /
          (((∏ p ∈ S, p).totient : ℕ) : ℝ) := by
            apply (div_le_div_iff_of_pos_right htotient).mpr
            exact_mod_cast hbad
    _ = _ := by push_cast; ring
theorem real_zero_and_one_hit_product_identity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, x i ≠ 0) :
    (∏ i : ι, x i) +
        ∑ i : ι, ∏ j ∈ (Finset.univ.erase i), x j =
      (∏ i : ι, x i) * (1 + ∑ i : ι, 1 / x i) := by
  have herase (i : ι) :
      (∏ j ∈ (Finset.univ.erase i), x j) = (∏ j : ι, x j) / x i := by
    apply (eq_div_iff (hx i)).mpr
    exact Finset.prod_erase_mul Finset.univ x (Finset.mem_univ i)
  simp_rw [herase, div_eq_mul_inv]
  rw [mul_add, mul_one, Finset.mul_sum]
  simp
theorem prime_crt_correction_normalized_identity (S : Finset ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ 3 < p) :
    ((((∏ p ∈ S, (p - 2)) +
      ∑ p : {p : ℕ // p ∈ S},
        ∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2) : ℕ) : ℝ) /
      (((∏ p ∈ S, p).totient : ℕ) : ℝ)) =
        (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))) *
          (1 + ∑ p ∈ S, 1 / ((p : ℝ) - 2)) := by
  classical
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (hsupport p hp).1
  have hfactor (p : ℕ) (hp : p ∈ S) :
      (((p - 2 : ℕ) : ℕ) : ℝ) = (p : ℝ) - 2 := by
    have hlarge := (hsupport p hp).2
    rw [Nat.cast_sub (by omega : 2 ≤ p)]
    norm_num
  have hzero :
      (((∏ p ∈ S, (p - 2)) : ℕ) : ℝ) =
        ∏ p : {p : ℕ // p ∈ S}, (((p : ℕ) : ℝ) - 2) := by
    calc
      (((∏ p ∈ S, (p - 2)) : ℕ) : ℝ) =
          ∏ p ∈ S, (((p - 2 : ℕ) : ℕ) : ℝ) := by norm_cast
      _ = ∏ p ∈ S, ((p : ℝ) - 2) := by
        apply Finset.prod_congr rfl
        intro p hp
        exact hfactor p hp
      _ = _ := (Finset.prod_coe_sort S (fun p : ℕ => (p : ℝ) - 2)).symm
  have hone (p : {p : ℕ // p ∈ S}) :
      (((∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2)) : ℕ) : ℝ) =
        ∏ q ∈ (Finset.univ.erase p), (((q : ℕ) : ℝ) - 2) := by
    calc
      (((∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2)) : ℕ) : ℝ) =
          ∏ q ∈ (Finset.univ.erase p), ((((q : ℕ) - 2 : ℕ) : ℕ) : ℝ) := by
            norm_cast
      _ = _ := by
        apply Finset.prod_congr rfl
        intro q _
        exact hfactor q q.2
  have hnonzero (p : {p : ℕ // p ∈ S}) : (((p : ℕ) : ℝ) - 2) ≠ 0 := by
    have hlarge : (3 : ℝ) < (p : ℕ) := by exact_mod_cast (hsupport p p.2).2
    linarith
  have hcorrection :
      ((((∏ p ∈ S, (p - 2)) +
        ∑ p : {p : ℕ // p ∈ S},
          ∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2) : ℕ) : ℝ)) =
        (∏ p : {p : ℕ // p ∈ S}, (((p : ℕ) : ℝ) - 2)) *
          (1 + ∑ p : {p : ℕ // p ∈ S}, 1 / (((p : ℕ) : ℝ) - 2)) := by
    rw [Nat.cast_add, Nat.cast_sum, hzero]
    simp_rw [hone]
    exact real_zero_and_one_hit_product_identity
      (fun p : {p : ℕ // p ∈ S} => (((p : ℕ) : ℝ) - 2)) hnonzero
  have hratio :
      (∏ p : {p : ℕ // p ∈ S}, (((p : ℕ) : ℝ) - 2)) /
          (((∏ p ∈ S, p).totient : ℕ) : ℝ) =
        ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) := by
    have hproduct :
        (∏ p : {p : ℕ // p ∈ S}, (((p : ℕ) : ℝ) - 2)) =
          ∏ p ∈ S, ((p : ℝ) - 2) :=
      Finset.prod_coe_sort S (fun p : ℕ => (p : ℝ) - 2)
    rw [hproduct, prime_support_totient_real_product S hprime,
      ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hlarge : (3 : ℝ) < p := by exact_mod_cast (hsupport p hp).2
    have hden : (p : ℝ) - 1 ≠ 0 := by linarith
    calc
      ((p : ℝ) - 2) / ((p : ℝ) - 1) =
          (((p : ℝ) - 1) - 1) / ((p : ℝ) - 1) := by ring
      _ = 1 - 1 / ((p : ℝ) - 1) := by rw [sub_div, div_self hden]
  rw [hcorrection]
  calc
    (∏ p : {p : ℕ // p ∈ S}, (((p : ℕ) : ℝ) - 2)) *
        (1 + ∑ p : {p : ℕ // p ∈ S}, 1 / (((p : ℕ) : ℝ) - 2)) /
          (((∏ p ∈ S, p).totient : ℕ) : ℝ) =
      ((∏ p : {p : ℕ // p ∈ S}, (((p : ℕ) : ℝ) - 2)) /
        (((∏ p ∈ S, p).totient : ℕ) : ℝ)) *
          (1 + ∑ p : {p : ℕ // p ∈ S}, 1 / (((p : ℕ) : ℝ) - 2)) := by ring
    _ = _ := by
      have hsum :
          (∑ p : {p : ℕ // p ∈ S}, 1 / (((p : ℕ) : ℝ) - 2)) =
            ∑ p ∈ S, 1 / ((p : ℝ) - 2) :=
        Finset.sum_coe_sort S (fun p : ℕ => 1 / ((p : ℝ) - 2))
      rw [hratio, hsum]
theorem actual_robust_density_deficit_le_manuscript_majorant (S : Finset ℕ)
    (b : ℕ → ℕ) (J : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime ∧ max J 3 < p)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    1 - ((robustResidues S b J).card : ℝ) /
          (((∏ p ∈ S, p).totient : ℕ) : ℝ) ≤
      (J : ℝ) * (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))) *
        (1 + ∑ p ∈ S, 1 / ((p : ℝ) - 2)) := by
  have hJ : ∀ p ∈ S, p.Prime ∧ J < p := by
    intro p hp
    exact ⟨(hsupport p hp).1,
      lt_of_le_of_lt (le_max_left J 3) (hsupport p hp).2⟩
  have hthree : ∀ p ∈ S, p.Prime ∧ 3 < p := by
    intro p hp
    exact ⟨(hsupport p hp).1,
      lt_of_le_of_lt (le_max_right J 3) (hsupport p hp).2⟩
  calc
    1 - ((robustResidues S b J).card : ℝ) /
          (((∏ p ∈ S, p).totient : ℕ) : ℝ)
      ≤ (J : ℝ) *
          (((∏ p ∈ S, (p - 2)) +
            ∑ p : {p : ℕ // p ∈ S},
              ∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2) : ℕ) : ℝ) /
            (((∏ p ∈ S, p).totient : ℕ) : ℝ) :=
          actual_robust_density_deficit_le S b J hJ hb
    _ = (J : ℝ) *
          ((((∏ p ∈ S, (p - 2)) +
            ∑ p : {p : ℕ // p ∈ S},
              ∏ q ∈ (Finset.univ.erase p), ((q : ℕ) - 2) : ℕ) : ℝ) /
            (((∏ p ∈ S, p).totient : ℕ) : ℝ)) := by ring
    _ = _ := by
      rw [prime_crt_correction_normalized_identity S hthree]
      ring
theorem exists_support_actual_robust_density_gt (J : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ max J 3 < p) ∧
      1 - ε < ((robustResidues S (fun _ => 1) J).card : ℝ) /
        (((∏ p ∈ S, p).totient : ℕ) : ℝ) := by
  obtain ⟨S, hsupport, hmajorant⟩ := exists_prime_support_robust_majorant_lt J hε
  refine ⟨S, hsupport, ?_⟩
  have hb : ∀ p ∈ S, Nat.Coprime ((fun _ : ℕ => 1) p) p := by
    intro p _
    simp
  have hdensity := actual_robust_density_deficit_le_manuscript_majorant
    S (fun _ => 1) J hsupport hb
  linarith
end Erdos689
end

section
open Finset
open scoped BigOperators
namespace Erdos689
def primeUnitCoordinate (S : Finset ℕ) (r : ℕ) :
    {p : ℕ // p ∈ S} → ℕ := fun p => r % (p : ℕ)
theorem actual_unit_coordinate_image_eq
    (S : Finset ℕ) (hsupport : ∀ p ∈ S, p.Prime) :
    (naturalUnitResidues (∏ p ∈ S, p)).image (primeUnitCoordinate S) =
      Fintype.piFinset (fun p : {p : ℕ // p ∈ S} =>
        Finset.Ico 1 (p : ℕ)) := by
  classical
  let W := ∏ p ∈ S, p
  let A := naturalUnitResidues W
  let V := Fintype.piFinset
    (fun p : {p : ℕ // p ∈ S} => Finset.Ico 1 (p : ℕ))
  have hinj : Set.InjOn (primeUnitCoordinate S) (A : Set ℕ) := by
    intro r hr r' hr' heq
    have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr'lt := Finset.mem_range.mp (Finset.mem_filter.mp hr').1
    apply prime_support_residue_coordinate_injective S hsupport hrlt hr'lt
    intro p hp
    exact congrFun heq ⟨p, hp⟩
  have hsubset : A.image (primeUnitCoordinate S) ⊆ V := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro p
    exact prime_support_unit_coordinate_mem S hsupport
      (Finset.mem_filter.mp hr).2 p.2
  have hcard : V.card = (A.image (primeUnitCoordinate S)).card := by
    rw [Finset.card_image_of_injOn hinj,
      natural_unit_residues_card W, prime_support_totient_product S hsupport]
    exact prime_unit_vector_card S
  exact Finset.eq_of_subset_of_card_le hsubset hcard.le
theorem switched_prime_hit_iff_mixed_coordinate
    {S : Finset ℕ} {b : ℕ → ℕ} {c r p : ℕ}
    (_hpS : p ∈ S) (hp : p.Prime)
    (hb : Nat.Coprime (b p) p) :
    b p ≡ c * r [MOD p] ↔
      ¬ p ∣ c ∧ r % p = designatedPrimeHit p c (b p) := by
  by_cases hdiv : p ∣ c
  · have htarget : (c * r) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdiv r)
    constructor
    · intro hhit
      change b p % p = (c * r) % p at hhit
      have hbdiv : p ∣ b p := Nat.dvd_of_mod_eq_zero (hhit.trans htarget)
      exact False.elim ((hp.coprime_iff_not_dvd.mp hb.symm) hbdiv)
    · intro h
      exact False.elim (h.1 hdiv)
  · have hc : Nat.Coprime c p :=
      (hp.coprime_iff_not_dvd.mpr hdiv).symm
    simpa [hdiv] using
      (actual_prime_hit_iff_coordinate_eq p c (b p) r hp hc hb)
noncomputable def mixedZeroHitCoordinates
    (S : Finset ℕ) (b : ℕ → ℕ) (c : ℕ) :
    Finset ({p : ℕ // p ∈ S} → ℕ) := by
  classical
  exact Fintype.piFinset fun p : {p : ℕ // p ∈ S} =>
    if (p : ℕ) ∣ c then Finset.Ico 1 (p : ℕ)
    else (Finset.Ico 1 (p : ℕ)).erase (designatedPrimeHit p c (b p))
theorem mixed_zero_hit_coordinates_card
    (S : Finset ℕ) (b : ℕ → ℕ) (c : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    (mixedZeroHitCoordinates S b c).card =
      ∏ p ∈ S, if p ∣ c then p - 1 else p - 2 := by
  classical
  unfold mixedZeroHitCoordinates
  rw [Fintype.card_piFinset]
  calc
    (∏ p : {p : ℕ // p ∈ S},
      (if (p : ℕ) ∣ c then Finset.Ico 1 (p : ℕ)
        else (Finset.Ico 1 (p : ℕ)).erase
          (designatedPrimeHit p c (b p))).card) =
        ∏ p : {p : ℕ // p ∈ S},
          if (p : ℕ) ∣ c then (p : ℕ) - 1 else (p : ℕ) - 2 := by
      apply Fintype.prod_congr
      intro p
      by_cases hdiv : (p : ℕ) ∣ c
      · simp [hdiv]
      · have hc : Nat.Coprime c (p : ℕ) :=
          ((hsupport p p.2).coprime_iff_not_dvd.mpr hdiv).symm
        have hdesign := (designated_prime_hit_spec p c (b p)
          (hsupport p p.2) hc (hb p p.2)).1
        simp [hdiv, Finset.card_erase_of_mem hdesign, Nat.sub_sub]
    _ = _ := Finset.prod_coe_sort S
      (fun p : ℕ => if p ∣ c then p - 1 else p - 2)
theorem actual_zero_hit_coordinate_image_eq
    (S : Finset ℕ) (b : ℕ → ℕ) (c : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    ((naturalUnitResidues (∏ p ∈ S, p)).filter
      fun r => switchedHits S b (c * r) = 0).image
        (primeUnitCoordinate S) = mixedZeroHitCoordinates S b c := by
  classical
  let W := ∏ p ∈ S, p
  let A := naturalUnitResidues W
  let V := Fintype.piFinset
    (fun p : {p : ℕ // p ∈ S} => Finset.Ico 1 (p : ℕ))
  have hfull := actual_unit_coordinate_image_eq S hsupport
  ext v
  constructor
  · intro hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hunit, hzero⟩ := Finset.mem_filter.mp hr
    have hmiss : ∀ p ∈ S, ¬ b p ≡ c * r [MOD p] := by
      exact Finset.card_filter_eq_zero_iff.mp hzero
    apply Fintype.mem_piFinset.mpr
    intro p
    have hcoordinate := prime_support_unit_coordinate_mem
      S hsupport (Finset.mem_filter.mp hunit).2 p.2
    by_cases hdiv : (p : ℕ) ∣ c
    · simpa [mixedZeroHitCoordinates, primeUnitCoordinate, hdiv] using hcoordinate
    · have hnot : r % (p : ℕ) ≠ designatedPrimeHit p c (b p) := by
        intro heq
        exact hmiss p p.2
          ((switched_prime_hit_iff_mixed_coordinate p.2
            (hsupport p p.2) (hb p p.2)).mpr ⟨hdiv, heq⟩)
      simpa [mixedZeroHitCoordinates, primeUnitCoordinate, hdiv, Finset.mem_erase] using
        And.intro hnot hcoordinate
  · intro hv
    have hvcoords : ∀ p : {p : ℕ // p ∈ S},
        v p ∈ if (p : ℕ) ∣ c then Finset.Ico 1 (p : ℕ)
          else (Finset.Ico 1 (p : ℕ)).erase
            (designatedPrimeHit p c (b p)) :=
      Fintype.mem_piFinset.mp hv
    have hvfull : v ∈ V := by
      apply Fintype.mem_piFinset.mpr
      intro p
      specialize hvcoords p
      split_ifs at hvcoords with hdiv
      · exact hvcoords
      · exact Finset.mem_of_mem_erase hvcoords
    have himage : v ∈ A.image (primeUnitCoordinate S) := by
      rw [hfull]
      exact hvfull
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp himage
    apply Finset.mem_image.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, heq⟩
    apply Finset.card_filter_eq_zero_iff.mpr
    intro p hp hhit
    have hmixed :=
      (switched_prime_hit_iff_mixed_coordinate hp (hsupport p hp)
        (hb p hp)).mp hhit
    have hcoord := hvcoords ⟨p, hp⟩
    rw [if_neg hmixed.1] at hcoord
    have hnot := (Finset.mem_erase.mp hcoord).1
    apply hnot
    rw [← heq]
    exact hmixed.2
theorem actual_zero_hit_unit_residues_card
    (S : Finset ℕ) (b : ℕ → ℕ) (c : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    ((Finset.range (∏ p ∈ S, p)).filter fun r =>
      Nat.Coprime r (∏ p ∈ S, p) ∧ switchedHits S b (c * r) = 0).card =
        ∏ p ∈ S, if p ∣ c then p - 1 else p - 2 := by
  classical
  let W := ∏ p ∈ S, p
  let A := (naturalUnitResidues W).filter
    fun r => switchedHits S b (c * r) = 0
  have hset : ((Finset.range W).filter fun r =>
      Nat.Coprime r W ∧ switchedHits S b (c * r) = 0) = A := by
    ext r
    simp [A, naturalUnitResidues, and_assoc]
  have hinj : Set.InjOn (primeUnitCoordinate S) (A : Set ℕ) := by
    intro r hr r' hr' heq
    have hrunit := (Finset.mem_filter.mp hr).1
    have hr'unit := (Finset.mem_filter.mp hr').1
    have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp hrunit).1
    have hr'lt := Finset.mem_range.mp (Finset.mem_filter.mp hr'unit).1
    apply prime_support_residue_coordinate_injective S hsupport hrlt hr'lt
    intro p hp
    exact congrFun heq ⟨p, hp⟩
  rw [hset, ← Finset.card_image_of_injOn hinj,
    actual_zero_hit_coordinate_image_eq S b c hsupport hb,
    mixed_zero_hit_coordinates_card S b c hsupport hb]
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
noncomputable def smoothRectangleExponentVectors (S : Finset ℕ) (E : ℕ) :
    Finset ({p : ℕ // p ∈ S} → ℕ) := by
  classical
  exact Fintype.piFinset fun _ : {p : ℕ // p ∈ S} => Finset.range (E + 1)
noncomputable def smoothRectangleCore (S : Finset ℕ) (k : ℕ)
    (v : {p : ℕ // p ∈ S} → ℕ) : ℕ :=
  2 ^ (k + 1) * ∏ p : {p : ℕ // p ∈ S}, (p : ℕ) ^ v p
theorem smoothRectangleCore_pos (S : Finset ℕ) (k : ℕ)
    (v : {p : ℕ // p ∈ S} → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime) :
    0 < smoothRectangleCore S k v := by
  unfold smoothRectangleCore
  apply Nat.mul_pos
  · positivity
  · exact Finset.prod_pos fun p _ => pow_pos (hsupport p p.2).pos _
theorem smoothRectangleCore_smooth (S : Finset ℕ) (k : ℕ)
    (v : {p : ℕ // p ∈ S} → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime) :
    deficiencySmoothCoefficient S (smoothRectangleCore S k v) := by
  refine ⟨smoothRectangleCore_pos S k v hsupport, ?_, ?_⟩
  · unfold smoothRectangleCore
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  · intro q hq hdiv
    unfold smoothRectangleCore at hdiv
    rcases hq.dvd_mul.mp hdiv with htwo | hproduct
    · left
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow htwo)
    · right
      obtain ⟨p, _, hp⟩ :=
        (hq.prime.dvd_finsetProd_iff
          (fun p : {p : ℕ // p ∈ S} => (p : ℕ) ^ v p)).mp hproduct
      have heq := (Nat.prime_dvd_prime_iff_eq hq (hsupport p p.2)).mp
        (hq.dvd_of_dvd_pow hp)
      simp [heq, p.2]
theorem smoothRectangleCore_factorization_two (S : Finset ℕ) (k : ℕ)
    (v : {p : ℕ // p ∈ S} → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : 2 ∉ S) :
    (smoothRectangleCore S k v).factorization 2 = k + 1 := by
  classical
  have hproduct : (∏ p : {p : ℕ // p ∈ S}, (p : ℕ) ^ v p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ =>
      pow_ne_zero _ (hsupport p p.2).ne_zero
  rw [smoothRectangleCore,
    Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hproduct,
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_prod_apply]
  · have hzero :
        (∑ p : {p : ℕ // p ∈ S}, ((p : ℕ) ^ v p).factorization 2) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        rw [(hsupport p p.2).factorization_pow, Finsupp.single_apply]
        have hpne : (p : ℕ) ≠ 2 := fun h => hodd (h ▸ p.2)
        simp [hpne]
    rw [hzero, add_zero]
  · intro p _
    exact pow_ne_zero _ (hsupport p p.2).ne_zero
theorem smoothRectangleCore_factorization_support (S : Finset ℕ) (k : ℕ)
    (v : {p : ℕ // p ∈ S} → ℕ) (p : {p : ℕ // p ∈ S})
    (hsupport : ∀ q ∈ S, q.Prime)
    (hodd : 2 ∉ S) :
    (smoothRectangleCore S k v).factorization (p : ℕ) = v p := by
  classical
  have hproduct : (∏ q : {q : ℕ // q ∈ S}, (q : ℕ) ^ v q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ =>
      pow_ne_zero _ (hsupport q q.2).ne_zero
  have hpne : (p : ℕ) ≠ 2 := fun h => hodd (h ▸ p.2)
  have htwo : (2 ^ (k + 1)).factorization (p : ℕ) = 0 := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_apply]
    simp [hpne.symm]
  rw [smoothRectangleCore,
    Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hproduct,
    Finsupp.add_apply, htwo, zero_add, Nat.factorization_prod_apply]
  · calc
      (∑ q : {q : ℕ // q ∈ S}, ((q : ℕ) ^ v q).factorization (p : ℕ)) =
          ((p : ℕ) ^ v p).factorization (p : ℕ) := by
            apply Finset.sum_eq_single p
            · intro q _ hqp
              rw [(hsupport q q.2).factorization_pow, Finsupp.single_apply]
              have hne : (q : ℕ) ≠ (p : ℕ) :=
                fun h => hqp (Subtype.ext h)
              simp [hne]
            · simp
      _ = v p := Nat.factorization_pow_self (hsupport p p.2)
  · intro q _
    exact pow_ne_zero _ (hsupport q q.2).ne_zero
theorem smoothRectangleCore_injective (S : Finset ℕ)
    (hsupport : ∀ p ∈ S, p.Prime) (hodd : 2 ∉ S) :
    Function.Injective
      (fun v : ℕ × ({p : ℕ // p ∈ S} → ℕ) =>
        smoothRectangleCore S v.1 v.2) := by
  intro v v' heq
  have htwo := congrArg (fun c : ℕ => c.factorization 2) heq
  rw [smoothRectangleCore_factorization_two S v.1 v.2 hsupport hodd,
    smoothRectangleCore_factorization_two S v'.1 v'.2 hsupport hodd] at htwo
  have hfirst : v.1 = v'.1 := Nat.add_right_cancel htwo
  apply Prod.ext hfirst
  funext p
  have hp := congrArg (fun c : ℕ => c.factorization (p : ℕ)) heq
  rwa [smoothRectangleCore_factorization_support S v.1 v.2 p hsupport hodd,
    smoothRectangleCore_factorization_support S v'.1 v'.2 p hsupport hodd] at hp
theorem smoothRectangleCore_support_dvd_iff (S : Finset ℕ) (k : ℕ)
    (v : {p : ℕ // p ∈ S} → ℕ) (p : {p : ℕ // p ∈ S})
    (hsupport : ∀ q ∈ S, q.Prime) (hodd : 2 ∉ S) :
    (p : ℕ) ∣ smoothRectangleCore S k v ↔ 0 < v p := by
  have hcore : smoothRectangleCore S k v ≠ 0 :=
    ne_of_gt (smoothRectangleCore_pos S k v hsupport)
  constructor
  · intro hdiv
    have hpositive := (hsupport p p.2).factorization_pos_of_dvd hcore hdiv
    rwa [smoothRectangleCore_factorization_support S k v p hsupport hodd] at hpositive
  · intro hpositive
    apply Nat.dvd_of_factorization_pos
    rw [smoothRectangleCore_factorization_support S k v p hsupport hodd]
    omega
noncomputable def smoothRectangleLocalWeight (p e : ℕ) : ℝ :=
  if e = 0 then ((p : ℝ) - 2) / ((p : ℝ) - 1)
  else ((p : ℝ)⁻¹) ^ e
theorem smoothRectangleLocalWeight_sum (p E : ℕ) :
    (∑ e ∈ Finset.range (E + 1), smoothRectangleLocalWeight p e) =
      truncatedSmoothDeficiencySelector p E := by
  rw [Finset.sum_range_succ']
  simp [smoothRectangleLocalWeight, truncatedSmoothDeficiencySelector, add_comm]
theorem smoothRectangleExponentVectors_euler_sum (S : Finset ℕ) (E : ℕ) :
    (∑ v ∈ smoothRectangleExponentVectors S E,
      ∏ p : {p : ℕ // p ∈ S}, smoothRectangleLocalWeight p (v p)) =
      ∏ p ∈ S, truncatedSmoothDeficiencySelector p E := by
  classical
  unfold smoothRectangleExponentVectors
  rw [← Finset.prod_univ_sum]
  calc
    (∏ p : {p : ℕ // p ∈ S},
      ∑ e ∈ Finset.range (E + 1), smoothRectangleLocalWeight p e) =
        ∏ p : {p : ℕ // p ∈ S}, truncatedSmoothDeficiencySelector p E := by
          apply Fintype.prod_congr
          intro p
          exact smoothRectangleLocalWeight_sum p E
    _ = ∏ p ∈ S, truncatedSmoothDeficiencySelector p E :=
      Finset.prod_coe_sort S fun p => truncatedSmoothDeficiencySelector p E
theorem smoothRectangleLocalWeight_eq_normalized_factor
    (p e : ℕ) (hp : p.Prime) :
    (((if 0 < e then p - 1 else p - 2 : ℕ) : ℝ) /
      (((p : ℝ) - 1) * (p : ℝ) ^ e)) =
        smoothRectangleLocalWeight p e := by
  have hpreal : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpne : (p : ℝ) ≠ 0 := by positivity
  have hpone : (p : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hpreal)
  by_cases he : e = 0
  · subst e
    simp [smoothRectangleLocalWeight,
      Nat.cast_sub (R := ℝ) hp.two_le]
  · have hepos : 0 < e := Nat.pos_of_ne_zero he
    rw [if_pos hepos, smoothRectangleLocalWeight, if_neg he,
      Nat.cast_sub (R := ℝ) hp.one_le]
    norm_num only [Nat.cast_one]
    calc
      ((p : ℝ) - 1) / (((p : ℝ) - 1) * (p : ℝ) ^ e) =
          ((p : ℝ) ^ e)⁻¹ := by field_simp
      _ = ((p : ℝ)⁻¹) ^ e := (inv_pow (p : ℝ) e).symm
theorem smoothRectangleCore_actual_zero_hit_weight
    (S : Finset ℕ) (b : ℕ → ℕ) (k : ℕ)
    (v : {p : ℕ // p ∈ S} → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    (((Finset.range (∏ p ∈ S, p)).filter fun r =>
        Nat.Coprime r (∏ p ∈ S, p) ∧
          switchedHits S b (smoothRectangleCore S k v * r) = 0).card : ℝ) *
        ((1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) *
          ((smoothRectangleCore S k v : ℕ) : ℝ)⁻¹) =
      ((2 : ℝ)⁻¹) ^ (k + 1) *
        ∏ p : {p : ℕ // p ∈ S}, smoothRectangleLocalWeight p (v p) := by
  classical
  have hcount :
      (((Finset.range (∏ p ∈ S, p)).filter fun r =>
        Nat.Coprime r (∏ p ∈ S, p) ∧
          switchedHits S b (smoothRectangleCore S k v * r) = 0).card : ℝ) =
        ∏ p : {p : ℕ // p ∈ S},
          (((if 0 < v p then (p : ℕ) - 1 else (p : ℕ) - 2) : ℕ) : ℝ) := by
    rw [actual_zero_hit_unit_residues_card S b
      (smoothRectangleCore S k v) hsupport hb]
    push_cast
    rw [← Finset.prod_coe_sort S]
    apply Fintype.prod_congr
    intro p
    by_cases hv : 0 < v p
    · have hdiv :=
        (smoothRectangleCore_support_dvd_iff S k v p hsupport hodd).mpr hv
      simp [hdiv, hv]
    · have hnotdiv :=
        mt (smoothRectangleCore_support_dvd_iff S k v p hsupport hodd).mp hv
      simp [hnotdiv, hv]
  have htotient :
      (((∏ p ∈ S, p).totient : ℕ) : ℝ) =
        ∏ p : {p : ℕ // p ∈ S}, ((p : ℝ) - 1) := by
    rw [prime_support_totient_real_product S hsupport]
    exact (Finset.prod_coe_sort S fun p : ℕ => ((p : ℝ) - 1)).symm
  have hcore :
      ((smoothRectangleCore S k v : ℕ) : ℝ) =
        (2 : ℝ) ^ (k + 1) *
          ∏ p : {p : ℕ // p ∈ S}, (p : ℝ) ^ v p := by
    simp [smoothRectangleCore]
  rw [hcount, htotient, hcore]
  calc
    (∏ p : {p : ℕ // p ∈ S},
      (((if 0 < v p then (p : ℕ) - 1 else (p : ℕ) - 2) : ℕ) : ℝ)) *
        ((1 / (∏ p : {p : ℕ // p ∈ S}, ((p : ℝ) - 1))) *
          ((2 : ℝ) ^ (k + 1) *
            ∏ p : {p : ℕ // p ∈ S}, (p : ℝ) ^ v p)⁻¹) =
      ((2 : ℝ)⁻¹) ^ (k + 1) *
        ((∏ p : {p : ℕ // p ∈ S},
          (((if 0 < v p then (p : ℕ) - 1 else (p : ℕ) - 2) : ℕ) : ℝ)) /
          ((∏ p : {p : ℕ // p ∈ S}, ((p : ℝ) - 1)) *
            (∏ p : {p : ℕ // p ∈ S}, (p : ℝ) ^ v p))) := by
            simp [div_eq_mul_inv, inv_pow]
            ring
    _ = ((2 : ℝ)⁻¹) ^ (k + 1) *
        ∏ p : {p : ℕ // p ∈ S},
          (((if 0 < v p then (p : ℕ) - 1 else (p : ℕ) - 2 : ℕ) : ℝ) /
            (((p : ℝ) - 1) * (p : ℝ) ^ v p)) := by
          congr 1
          rw [← Finset.prod_mul_distrib, Finset.prod_div_distrib]
    _ = _ := by
      congr 1
      apply Fintype.prod_congr
      intro p
      exact smoothRectangleLocalWeight_eq_normalized_factor
        p (v p) (hsupport p p.2)
noncomputable def smoothRectangleFamily
    (S : Finset ℕ) (b : ℕ → ℕ) (E : ℕ) : Finset (ℕ × ℕ) := by
  classical
  let indices :=
    (Finset.range E).product (smoothRectangleExponentVectors S E)
  let representatives := Finset.range (∏ p ∈ S, p)
  exact ((indices.product representatives).filter fun v =>
    Nat.Coprime v.2 (∏ p ∈ S, p) ∧
      switchedHits S b (smoothRectangleCore S v.1.1 v.1.2 * v.2) = 0).image
        fun v => (smoothRectangleCore S v.1.1 v.1.2, v.2)
theorem smoothRectangleFamilyEncoding_injective
    (S : Finset ℕ) (hsupport : ∀ p ∈ S, p.Prime) (hodd : 2 ∉ S) :
    Function.Injective
      (fun v : (ℕ × ({p : ℕ // p ∈ S} → ℕ)) × ℕ =>
        (smoothRectangleCore S v.1.1 v.1.2, v.2)) := by
  intro v v' heq
  have hcore := congrArg Prod.fst heq
  have hindices := smoothRectangleCore_injective S hsupport hodd hcore
  have hresidue := congrArg Prod.snd heq
  exact Prod.ext hindices hresidue
theorem smoothRectangleFamily_admissible
    (S : Finset ℕ) (b : ℕ → ℕ) (E : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime) :
    ∀ v ∈ smoothRectangleFamily S b E,
      admissibleSmoothDeficiencyCore S b v := by
  classical
  intro v hv
  unfold smoothRectangleFamily at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hproduct, hcoprime, hzero⟩ := Finset.mem_filter.mp hu
  have hrepresentative := (Finset.mem_product.mp hproduct).2
  exact ⟨smoothRectangleCore_smooth S u.1.1 u.1.2 hsupport,
    Finset.mem_range.mp hrepresentative, hcoprime, hzero⟩
theorem smoothRectangleFamily_weight_eq
    (S : Finset ℕ) (b : ℕ → ℕ) (E : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    (∑ v ∈ smoothRectangleFamily S b E,
      (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * ((v.1 : ℝ)⁻¹)) =
        truncatedInitialDeficiencyCoefficient S E := by
  classical
  unfold smoothRectangleFamily
  rw [Finset.sum_image]
  · rw [Finset.sum_filter]
    have hsplit :
        (∑ a ∈
          ((Finset.range E).product (smoothRectangleExponentVectors S E)).product
            (Finset.range (∏ p ∈ S, p)),
          if Nat.Coprime a.2 (∏ p ∈ S, p) ∧
            switchedHits S b (smoothRectangleCore S a.1.1 a.1.2 * a.2) = 0 then
              (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) *
                ((smoothRectangleCore S a.1.1 a.1.2 : ℕ) : ℝ)⁻¹
          else 0) =
        (∑ x ∈ (Finset.range E).product (smoothRectangleExponentVectors S E),
          ∑ r ∈ Finset.range (∏ p ∈ S, p),
            if Nat.Coprime r (∏ p ∈ S, p) ∧
              switchedHits S b (smoothRectangleCore S x.1 x.2 * r) = 0 then
                (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) *
                  ((smoothRectangleCore S x.1 x.2 : ℕ) : ℝ)⁻¹
            else 0) := by
      exact Finset.sum_product
        ((Finset.range E).product (smoothRectangleExponentVectors S E))
        (Finset.range (∏ p ∈ S, p))
        (fun a => if Nat.Coprime a.2 (∏ p ∈ S, p) ∧
          switchedHits S b (smoothRectangleCore S a.1.1 a.1.2 * a.2) = 0 then
            (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) *
              ((smoothRectangleCore S a.1.1 a.1.2 : ℕ) : ℝ)⁻¹
          else 0)
    have hsum :
        (∑ x ∈ (Finset.range E).product (smoothRectangleExponentVectors S E),
          ∑ r ∈ Finset.range (∏ p ∈ S, p),
            if Nat.Coprime r (∏ p ∈ S, p) ∧
              switchedHits S b (smoothRectangleCore S x.1 x.2 * r) = 0 then
                (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) *
                  ((smoothRectangleCore S x.1 x.2 : ℕ) : ℝ)⁻¹
            else 0) =
          ∑ x ∈ (Finset.range E).product (smoothRectangleExponentVectors S E),
            ((2 : ℝ)⁻¹) ^ (x.1 + 1) *
              ∏ p : {p : ℕ // p ∈ S}, smoothRectangleLocalWeight p (x.2 p) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact smoothRectangleCore_actual_zero_hit_weight
        S b x.1 x.2 hsupport hodd hb
    rw [hsplit, hsum]
    have hcoordinates :
        (∑ x ∈ (Finset.range E).product (smoothRectangleExponentVectors S E),
          ((2 : ℝ)⁻¹) ^ (x.1 + 1) *
            ∏ p : {p : ℕ // p ∈ S}, smoothRectangleLocalWeight p (x.2 p)) =
        (∑ k ∈ Finset.range E,
          ∑ v ∈ smoothRectangleExponentVectors S E,
            ((2 : ℝ)⁻¹) ^ (k + 1) *
              ∏ p : {p : ℕ // p ∈ S}, smoothRectangleLocalWeight p (v p)) :=
      Finset.sum_product (Finset.range E) (smoothRectangleExponentVectors S E)
        (fun x => ((2 : ℝ)⁻¹) ^ (x.1 + 1) *
          ∏ p : {p : ℕ // p ∈ S}, smoothRectangleLocalWeight p (x.2 p))
    rw [hcoordinates]
    simp_rw [← Finset.mul_sum]
    rw [smoothRectangleExponentVectors_euler_sum]
    unfold truncatedInitialDeficiencyCoefficient
      truncatedDyadicDeficiencyCoefficient
    rw [Finset.sum_mul]
  · intro x hx y hy heq
    exact smoothRectangleFamilyEncoding_injective S hsupport hodd heq
theorem initial_deficiency_rectangular_realization
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    ∀ E : ℕ, ∃ F : Finset (ℕ × ℕ),
      (∀ v ∈ F, admissibleSmoothDeficiencyCore S b v) ∧
        (∑ v ∈ F,
          (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * ((v.1 : ℝ)⁻¹)) =
            truncatedInitialDeficiencyCoefficient S E := by
  intro E
  exact ⟨smoothRectangleFamily S b E,
    smoothRectangleFamily_admissible S b E hsupport,
    smoothRectangleFamily_weight_eq S b E hsupport hodd hb⟩
theorem initial_deficiency_eventual_one_lower (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ (deficiency n (initialAssignment S b) : ℝ) /
        ((n : ℝ) / Real.log n) :=
  (initial_deficiency_eventual_one_lower_of_rectangular_realization (hOMAStop1 := hOMAStop1))
    S b hsupport (initial_deficiency_rectangular_realization S b hsupport hodd hb)
    ε hε
end Erdos689
end

section
namespace Erdos689
def externalPrimeFactors (S : Finset ℕ) (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => p ≠ 2 ∧ p ∉ S
theorem externalPrimeFactors_subset_coveredPrimes
    {S : Finset ℕ} {b : ℕ → ℕ} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    externalPrimeFactors S m ⊆ coveredPrimes n (initialAssignment S b) m := by
  intro p hp
  obtain ⟨hfactor, hpnotwo, hpnotS⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hfactor
  have hdiv := Nat.dvd_of_mem_primeFactors hfactor
  have hpm : p ≤ m := Nat.le_of_dvd (by omega) hdiv
  apply mem_coveredPrimes_iff.mpr
  refine ⟨hprime.one_le, hpm.trans hmn, hprime, ?_⟩
  have hzero : initialAssignment S b p = 0 := by
    simp [initialAssignment, hpnotwo, hpnotS]
  exact (zero_class_hit_iff_dvd hzero).mpr hdiv
theorem externalPrimeFactors_card_le_coverage
    {S : Finset ℕ} {b : ℕ → ℕ} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (externalPrimeFactors S m).card ≤ coverage n (initialAssignment S b) m := by
  exact Finset.card_le_card (externalPrimeFactors_subset_coveredPrimes hm hmn)
theorem deficient_externalPrimeFactors_card_le_one
    {S : Finset ℕ} {b : ℕ → ℕ} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdeficient : coverage n (initialAssignment S b) m < 2) :
    (externalPrimeFactors S m).card ≤ 1 := by
  have hbound := externalPrimeFactors_card_le_coverage
    (S := S) (b := b) hm hmn
  omega
theorem deficient_external_prime_factor_unique
    {S : Finset ℕ} {b : ℕ → ℕ} {m n p q : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdeficient : coverage n (initialAssignment S b) m < 2)
    (hp : p ∈ externalPrimeFactors S m)
    (hq : q ∈ externalPrimeFactors S m) :
    p = q := by
  exact Finset.card_le_one.mp
    (deficient_externalPrimeFactors_card_le_one hm hmn hdeficient) p hp q hq
theorem two_mem_initial_coveredPrimes_of_odd
    {S : Finset ℕ} {b : ℕ → ℕ} {m n : ℕ}
    (hn : 2 ≤ n) (hodd : m % 2 = 1) :
    2 ∈ coveredPrimes n (initialAssignment S b) m := by
  apply mem_coveredPrimes_iff.mpr
  refine ⟨by omega, hn, Nat.prime_two, ?_⟩
  simp [initialAssignment, Nat.ModEq, hodd]
theorem initialAssignment_coveredPrimes_eq_parity_union_support_union_external
    {S : Finset ℕ} {b : ℕ → ℕ} {m n : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ s ≤ n)
    (htwo : 2 ∉ S) (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 2 ≤ n) :
    coveredPrimes n (initialAssignment S b) m =
      (if m % 2 = 1 then {2} else ∅) ∪
        (S.filter fun s => b s ≡ m [MOD s]) ∪
        externalPrimeFactors S m := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨_, _, hprime, hhit⟩ := mem_coveredPrimes_iff.mp hp
    by_cases hp2 : p = 2
    · subst p
      have hodd : m % 2 = 1 := by
        simpa [initialAssignment, Nat.ModEq, eq_comm] using hhit
      simp [hodd]
    · by_cases hpS : p ∈ S
      · have hswitched : b p ≡ m [MOD p] := by
          simpa [initialAssignment, hp2, hpS] using hhit
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, hswitched⟩))
      · have hzero : initialAssignment S b p = 0 := by
          simp [initialAssignment, hp2, hpS]
        have hdiv := (zero_class_hit_iff_dvd hzero).mp hhit
        have hfactor : p ∈ m.primeFactors := by
          exact Nat.mem_primeFactors.mpr ⟨hprime, hdiv, by omega⟩
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hfactor, hp2, hpS⟩)
  · intro hp
    rcases Finset.mem_union.mp hp with hleft | hexternal
    · rcases Finset.mem_union.mp hleft with hparity | hswitched
      · by_cases hodd : m % 2 = 1
        · have hp2 : p = 2 := by simpa [hodd] using hparity
          subst p
          exact two_mem_initial_coveredPrimes_of_odd hn hodd
        · simp [hodd] at hparity
      · obtain ⟨hpS, hhit⟩ := Finset.mem_filter.mp hswitched
        have hpnotwo : p ≠ 2 := by
          intro hp2
          subst p
          exact htwo hpS
        obtain ⟨hprime, hpn⟩ := hsupport p hpS
        apply mem_coveredPrimes_iff.mpr
        refine ⟨hprime.one_le, hpn, hprime, ?_⟩
        simpa [initialAssignment, hpnotwo, hpS] using hhit
    · exact externalPrimeFactors_subset_coveredPrimes hm hmn hexternal
theorem initialAssignment_coverage_eq_parity_add_switched_add_external
    {S : Finset ℕ} {b : ℕ → ℕ} {m n : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ s ≤ n)
    (htwo : 2 ∉ S) (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 2 ≤ n) :
    coverage n (initialAssignment S b) m =
      (if m % 2 = 1 then 1 else 0) + switchedHits S b m +
        (externalPrimeFactors S m).card := by
  classical
  let P : Finset ℕ := if m % 2 = 1 then {2} else ∅
  let T : Finset ℕ := S.filter fun s => b s ≡ m [MOD s]
  let E : Finset ℕ := externalPrimeFactors S m
  have hPT : Disjoint P T := by
    apply Finset.disjoint_left.mpr
    intro p hp hT
    by_cases hodd : m % 2 = 1
    · have hp2 : p = 2 := by simpa [P, hodd] using hp
      subst p
      exact htwo (Finset.mem_filter.mp hT).1
    · simp [P, hodd] at hp
  have hPTE : Disjoint (P ∪ T) E := by
    apply Finset.disjoint_left.mpr
    intro p hp hE
    obtain ⟨_, hpnotwo, hpnotS⟩ := Finset.mem_filter.mp hE
    rcases Finset.mem_union.mp hp with hP | hT
    · by_cases hodd : m % 2 = 1
      · have hp2 : p = 2 := by simpa [P, hodd] using hP
        exact hpnotwo hp2
      · simp [P, hodd] at hP
    · exact hpnotS (Finset.mem_filter.mp hT).1
  change (coveredPrimes n (initialAssignment S b) m).card = _
  rw [initialAssignment_coveredPrimes_eq_parity_union_support_union_external
    hsupport htwo hm hmn hn]
  change ((P ∪ T) ∪ E).card =
    (if m % 2 = 1 then 1 else 0) + switchedHits S b m + E.card
  rw [Finset.card_union_of_disjoint hPTE,
    Finset.card_union_of_disjoint hPT]
  by_cases hodd : m % 2 = 1 <;> simp [P, T, switchedHits, hodd]
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
def supportSmoothNumbersUpTo (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m => m.primeFactors ⊆ S
theorem support_prime_lt_smooth_cutoff {S : Finset ℕ} {p : ℕ}
    (hp : p ∈ S) : p < S.sup id + 1 := by
  have hle : p ≤ S.sup id := Finset.le_sup (f := @id ℕ) hp
  omega
theorem mem_smoothNumbers_of_primeFactors_subset_support
    {S : Finset ℕ} {m : ℕ} (hm : m ≠ 0)
    (hsupport : m.primeFactors ⊆ S) :
    m ∈ Nat.smoothNumbers (S.sup id + 1) := by
  apply Nat.mem_smoothNumbers_of_primeFactors_subset hm
  intro p hp
  exact Finset.mem_range.mpr
    (support_prime_lt_smooth_cutoff (hsupport hp))
theorem supportSmoothNumbersUpTo_subset (S : Finset ℕ) (n : ℕ) :
    supportSmoothNumbersUpTo S n ⊆
      Nat.smoothNumbersUpTo n (S.sup id + 1) := by
  intro m hm
  obtain ⟨hinterval, hsupport⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmpos, hmn⟩ := Finset.mem_Icc.mp hinterval
  exact Nat.mem_smoothNumbersUpTo.mpr
    ⟨hmn, mem_smoothNumbers_of_primeFactors_subset_support
      (by omega) hsupport⟩
theorem supportSmoothNumbersUpTo_card_le (S : Finset ℕ) (n : ℕ) :
    (supportSmoothNumbersUpTo S n).card ≤
      2 ^ (S.sup id + 1).primesBelow.card * n.sqrt := by
  exact (Finset.card_le_card (supportSmoothNumbersUpTo_subset S n)).trans
    (Nat.smoothNumbersUpTo_card_le n (S.sup id + 1))
theorem log_div_sqrt_nat_tendsto_zero :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ))
      atTop (nhds 0) := by
  have hreal :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hnat := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Real.sqrt_eq_rpow, Function.comp_def] using hnat
theorem supportSmoothNumbersUpTo_normalized_tendsto_zero (S : Finset ℕ) :
    Tendsto
      (fun n : ℕ =>
        ((supportSmoothNumbersUpTo S n).card : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop (nhds 0) := by
  let C : ℝ := (2 ^ (S.sup id + 1).primesBelow.card : ℕ)
  have hC : 0 ≤ C := by positivity
  have hupper : Tendsto
      (fun n : ℕ => C * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)))
      atTop (nhds 0) := by
    simpa using log_div_sqrt_nat_tendsto_zero.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (by norm_num) hnreal
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
    have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
    have hcard : ((supportSmoothNumbersUpTo S n).card : ℝ) ≤
        C * (n.sqrt : ℝ) := by
      dsimp [C]
      exact_mod_cast supportSmoothNumbersUpTo_card_le S n
    have hrootbound : (n.sqrt : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.nat_sqrt_le_real_sqrt
    calc
      ((supportSmoothNumbersUpTo S n).card : ℝ) /
          ((n : ℝ) / Real.log n) ≤
        (C * Real.sqrt (n : ℝ)) / ((n : ℝ) / Real.log n) := by
          apply (div_le_div_iff_of_pos_right (div_pos hnpos hlog)).mpr
          exact hcard.trans (mul_le_mul_of_nonneg_left hrootbound hC)
      _ = C * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
          have hsquare : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
            Real.sq_sqrt hnpos.le
          field_simp
          nlinarith
noncomputable def smoothReciprocalRpow (a : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-a)
  map_one' := by simp
  map_mul' m n := by
    push_cast
    exact Real.mul_rpow (by positivity) (by positivity)
theorem smoothReciprocalRpow_prime_norm_lt_one {a : ℝ} (ha : 0 < a)
    {p : ℕ} (hp : p.Prime) :
    ‖smoothReciprocalRpow a p‖ < 1 := by
  have hpone : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hppos : (0 : ℝ) < (p : ℝ) := lt_trans (by norm_num) hpone
  change ‖(p : ℝ) ^ (-a)‖ < 1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hppos.le _)]
  exact Real.rpow_lt_one_of_one_lt_of_neg hpone (neg_lt_zero.mpr ha)
theorem supportSmooth_reciprocal_rpow_hasSum
    (S : Finset ℕ) {a : ℝ} (ha : 0 < a) :
    HasSum
      (fun m : Nat.factoredNumbers S => ((m : ℕ) : ℝ) ^ (-a))
      (∏ p ∈ S with p.Prime, (1 - (p : ℝ) ^ (-a))⁻¹) := by
  have heuler :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := smoothReciprocalRpow a)
      (fun {_} hp => smoothReciprocalRpow_prime_norm_lt_one ha hp) S
  exact heuler.2
theorem supportSmooth_reciprocal_rpow_summable
    (S : Finset ℕ) {a : ℝ} (ha : 0 < a) :
    Summable
      (fun m : Nat.factoredNumbers S => ((m : ℕ) : ℝ) ^ (-a)) :=
  (supportSmooth_reciprocal_rpow_hasSum S ha).summable
theorem supportSmooth_reciprocal_rpow_tsum
    (S : Finset ℕ) {a : ℝ} (ha : 0 < a) :
    (∑' m : Nat.factoredNumbers S, ((m : ℕ) : ℝ) ^ (-a)) =
      ∏ p ∈ S with p.Prime, (1 - (p : ℝ) ^ (-a))⁻¹ :=
  (supportSmooth_reciprocal_rpow_hasSum S ha).tsum_eq
theorem supportSmooth_reciprocal_rankin_tail
    (S : Finset ℕ) (F : Finset (Nat.factoredNumbers S))
    {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθone : θ < 1)
    (hlarge : ∀ m ∈ F, R ≤ ((m : ℕ) : ℝ)) :
    (∑ m ∈ F, (((m : ℕ) : ℝ))⁻¹) ≤
      R ^ (-θ) *
        (∏ p ∈ S with p.Prime,
          (1 - (p : ℝ) ^ (-(1 - θ)))⁻¹) := by
  have hremaining : 0 < 1 - θ := sub_pos.mpr hθone
  have hsummable :=
    supportSmooth_reciprocal_rpow_summable S hremaining
  have hmass :
      (∑ m ∈ F, (((m : ℕ) : ℝ)) ^ (-(1 - θ))) ≤
        ∏ p ∈ S with p.Prime,
          (1 - (p : ℝ) ^ (-(1 - θ)))⁻¹ := by
    calc
      (∑ m ∈ F, (((m : ℕ) : ℝ)) ^ (-(1 - θ))) ≤
          ∑' m : Nat.factoredNumbers S,
            (((m : ℕ) : ℝ)) ^ (-(1 - θ)) :=
        hsummable.sum_le_tsum F fun m _ =>
          Real.rpow_nonneg (by positivity) _
      _ = _ := supportSmooth_reciprocal_rpow_tsum S hremaining
  calc
    (∑ m ∈ F, (((m : ℕ) : ℝ))⁻¹) ≤
        ∑ m ∈ F,
          R ^ (-θ) * (((m : ℕ) : ℝ)) ^ (-(1 - θ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmpos : (0 : ℝ) < ((m : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero m.property.1
      have hcompare :
          (((m : ℕ) : ℝ)) ^ (-θ) ≤ R ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos hR (hlarge m hm) (by linarith)
      calc
        (((m : ℕ) : ℝ))⁻¹ =
            (((m : ℕ) : ℝ)) ^ (-θ) *
              (((m : ℕ) : ℝ)) ^ (-(1 - θ)) := by
          rw [← Real.rpow_add hmpos]
          convert (Real.rpow_neg_one (((m : ℕ) : ℝ))).symm using 1
          ring_nf
        _ ≤ R ^ (-θ) * (((m : ℕ) : ℝ)) ^ (-(1 - θ)) :=
          mul_le_mul_of_nonneg_right hcompare
            (Real.rpow_nonneg hmpos.le _)
    _ = R ^ (-θ) *
          (∑ m ∈ F, (((m : ℕ) : ℝ)) ^ (-(1 - θ))) := by
      rw [Finset.mul_sum]
    _ ≤ R ^ (-θ) *
          (∏ p ∈ S with p.Prime,
            (1 - (p : ℝ) ^ (-(1 - θ)))⁻¹) :=
      mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hR.le _)
theorem deficiencySmoothCoefficient_mem_factoredNumbers
    {S : Finset ℕ} {c : ℕ}
    (hc : deficiencySmoothCoefficient S c) :
    c ∈ Nat.factoredNumbers (insert 2 S) := by
  apply Nat.mem_factoredNumbers'.mpr
  intro p hp hdiv
  rcases hc.2.2 p hp hdiv with htwo | hsupport
  · exact htwo ▸ Finset.mem_insert_self 2 S
  · exact Finset.mem_insert_of_mem hsupport
theorem supportSmooth_reciprocal_rankin_tail_finset
    (S F : Finset ℕ) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθone : θ < 1)
    (hsmooth : ∀ m ∈ F, m ∈ Nat.factoredNumbers S)
    (hlarge : ∀ m ∈ F, R ≤ (m : ℝ)) :
    (∑ m ∈ F, (m : ℝ)⁻¹) ≤
      R ^ (-θ) *
        (∏ p ∈ S with p.Prime,
          (1 - (p : ℝ) ^ (-(1 - θ)))⁻¹) := by
  let embedding : {m : ℕ // m ∈ F} ↪ Nat.factoredNumbers S :=
    ⟨fun m => ⟨m, hsmooth m m.property⟩, by
      intro m m' heq
      apply Subtype.ext
      exact congrArg (fun x : Nat.factoredNumbers S => (x : ℕ)) heq⟩
  let lifted := F.attach.map embedding
  have hlarge_lifted :
      ∀ m ∈ lifted, R ≤ ((m : ℕ) : ℝ) := by
    intro m hm
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hm
    subst m
    exact hlarge v v.property
  have htail := supportSmooth_reciprocal_rankin_tail
    S lifted hR hθ hθone hlarge_lifted
  have hsum :
      (∑ m ∈ lifted, (((m : ℕ) : ℝ))⁻¹) =
        ∑ m ∈ F, (m : ℝ)⁻¹ := by
    dsimp [lifted]
    rw [Finset.sum_map]
    change (∑ m ∈ F.attach, ((m.val : ℝ))⁻¹) = _
    exact Finset.sum_attach F fun m => (m : ℝ)⁻¹
  rwa [hsum] at htail
def supportSmoothInitialDeficiency (S T : Finset ℕ) (b : ℕ → ℕ)
    (n : ℕ) : ℕ :=
  ∑ m ∈ supportSmoothNumbersUpTo T n,
    (2 - coverage n (initialAssignment S b) m)
theorem supportSmoothInitialDeficiency_le_two_card
    (S T : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) :
    supportSmoothInitialDeficiency S T b n ≤
      2 * (supportSmoothNumbersUpTo T n).card := by
  unfold supportSmoothInitialDeficiency
  calc
    (∑ m ∈ supportSmoothNumbersUpTo T n,
      (2 - coverage n (initialAssignment S b) m)) ≤
        ∑ _m ∈ supportSmoothNumbersUpTo T n, 2 := by
          apply Finset.sum_le_sum
          intro m hm
          omega
    _ = 2 * (supportSmoothNumbersUpTo T n).card := by simp [Nat.mul_comm]
theorem supportSmoothInitialDeficiency_normalized_tendsto_zero
    (S T : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto
      (fun n : ℕ =>
        (supportSmoothInitialDeficiency S T b n : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop (nhds 0) := by
  have hupper : Tendsto
      (fun n : ℕ =>
        (2 : ℝ) * (((supportSmoothNumbersUpTo T n).card : ℝ) /
          ((n : ℝ) / Real.log n)))
      atTop (nhds 0) := by
    simpa using (supportSmoothNumbersUpTo_normalized_tendsto_zero T).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hden : 0 < (n : ℝ) / Real.log n :=
      div_pos (by positivity) (Real.log_pos hnreal)
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hden).mpr
    exact_mod_cast supportSmoothInitialDeficiency_le_two_card S T b n
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
noncomputable def initialDeficiencyExternalTargets
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun m =>
    coverage n (initialAssignment S b) m < 2 ∧
      (externalPrimeFactors S m).Nonempty
noncomputable def initialDeficiencyExternalFreeWeight
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact ∑ m ∈ (Finset.Icc 1 n).filter
    (fun m => externalPrimeFactors S m = ∅),
      (2 - coverage n (initialAssignment S b) m)
theorem externalPrimeFactors_eq_empty_iff_primeFactors_subset
    (S : Finset ℕ) (m : ℕ) :
    externalPrimeFactors S m = ∅ ↔ m.primeFactors ⊆ insert 2 S := by
  classical
  constructor
  · intro hempty p hp
    by_cases htwo : p = 2
    · simp [htwo]
    · have hsupport : p ∈ S := by
        by_contra hnot
        have hexternal : p ∈ externalPrimeFactors S m :=
          Finset.mem_filter.mpr ⟨hp, htwo, hnot⟩
        rw [hempty] at hexternal
        simp at hexternal
      exact Finset.mem_insert_of_mem hsupport
  · intro hsubset
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨p, hp⟩
    obtain ⟨hfactor, htwo, hsupport⟩ := Finset.mem_filter.mp hp
    rcases Finset.mem_insert.mp (hsubset hfactor) with heq | hmem
    · exact htwo heq
    · exact hsupport hmem
theorem initialDeficiencyExternalTargets_coverage_eq_one
    {S : Finset ℕ} {b : ℕ → ℕ} {n m : ℕ}
    (hm : m ∈ initialDeficiencyExternalTargets S b n) :
    coverage n (initialAssignment S b) m = 1 := by
  obtain ⟨hinterval, hdeficient, hexternal⟩ := Finset.mem_filter.mp hm
  obtain ⟨hone, hmn⟩ := Finset.mem_Icc.mp hinterval
  have hcard : 0 < (externalPrimeFactors S m).card :=
    Finset.card_pos.mpr hexternal
  have hbound := externalPrimeFactors_card_le_coverage
    (S := S) (b := b) hone hmn
  omega
theorem initialDeficiencyExternalTargets_external_card_eq_one
    {S : Finset ℕ} {b : ℕ → ℕ} {n m : ℕ}
    (hm : m ∈ initialDeficiencyExternalTargets S b n) :
    (externalPrimeFactors S m).card = 1 := by
  obtain ⟨hinterval, hdeficient, hexternal⟩ := Finset.mem_filter.mp hm
  obtain ⟨hone, hmn⟩ := Finset.mem_Icc.mp hinterval
  have hpositive := Finset.card_pos.mpr hexternal
  have hupper := deficient_externalPrimeFactors_card_le_one
    (S := S) (b := b) hone hmn hdeficient
  omega
theorem initial_deficiency_eq_externalFreeWeight_add_externalTargets
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) :
    deficiency n (initialAssignment S b) =
      initialDeficiencyExternalFreeWeight S b n +
        (initialDeficiencyExternalTargets S b n).card := by
  classical
  let interval : Finset ℕ := Finset.Icc 1 n
  let token : ℕ → ℕ := fun m => 2 - coverage n (initialAssignment S b) m
  have hsplit := Finset.sum_filter_add_sum_filter_not interval
    (fun m => externalPrimeFactors S m = ∅) token
  have hsecond :
      (∑ m ∈ interval.filter
        (fun m => ¬ externalPrimeFactors S m = ∅), token m) =
        (initialDeficiencyExternalTargets S b n).card := by
    rw [Finset.card_eq_sum_ones]
    have hfilter :
        initialDeficiencyExternalTargets S b n =
          (interval.filter (fun m => ¬ externalPrimeFactors S m = ∅)).filter
            (fun m => coverage n (initialAssignment S b) m < 2) := by
      ext m
      simp only [initialDeficiencyExternalTargets, interval, Finset.mem_filter]
      constructor
      · rintro ⟨hinterval, hdef, hnonempty⟩
        exact ⟨⟨hinterval, Finset.nonempty_iff_ne_empty.mp hnonempty⟩, hdef⟩
      · rintro ⟨⟨hinterval, hne⟩, hdef⟩
        exact ⟨hinterval, hdef, Finset.nonempty_iff_ne_empty.mpr hne⟩
    rw [hfilter]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hdef : coverage n (initialAssignment S b) m < 2
    · have hinterval := (Finset.mem_filter.mp hm).1
      have hne := (Finset.mem_filter.mp hm).2
      have htarget : m ∈ initialDeficiencyExternalTargets S b n := by
        apply Finset.mem_filter.mpr
        exact ⟨hinterval, hdef, Finset.nonempty_iff_ne_empty.mpr hne⟩
      have hcoverage := initialDeficiencyExternalTargets_coverage_eq_one htarget
      simp [token, hcoverage]
    · have hle : 2 ≤ coverage n (initialAssignment S b) m := by omega
      simp [token, hdef, Nat.sub_eq_zero_of_le hle]
  change (∑ m ∈ interval, token m) = _
  rw [← hsplit, hsecond]
  rfl
theorem initialDeficiencyExternalFreeWeight_eq_supportSmoothInitialDeficiency
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) :
    initialDeficiencyExternalFreeWeight S b n =
      supportSmoothInitialDeficiency S (insert 2 S) b n := by
  classical
  unfold initialDeficiencyExternalFreeWeight supportSmoothInitialDeficiency
    supportSmoothNumbersUpTo
  congr 1
  ext m
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ =>
    externalPrimeFactors_eq_empty_iff_primeFactors_subset S m
theorem initialDeficiencyExternalFreeWeight_normalized_tendsto_zero
    (S : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto
      (fun n : ℕ =>
        (initialDeficiencyExternalFreeWeight S b n : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop (nhds 0) := by
  simpa only [initialDeficiencyExternalFreeWeight_eq_supportSmoothInitialDeficiency]
    using supportSmoothInitialDeficiency_normalized_tendsto_zero S (insert 2 S) b
noncomputable def initialDeficiencySimpleExternalTargets
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (initialDeficiencyExternalTargets S b n).filter fun m =>
    ¬ ∃ p ∈ externalPrimeFactors S m, p ^ 2 ∣ m
noncomputable def initialDeficiencyPrimePowerTargets
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (initialDeficiencyExternalTargets S b n).filter fun m =>
    ∃ p ∈ externalPrimeFactors S m, p ^ 2 ∣ m
theorem initialDeficiencyExternalTargets_card_eq_simple_add_primePower
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) :
    (initialDeficiencyExternalTargets S b n).card =
      (initialDeficiencySimpleExternalTargets S b n).card +
        (initialDeficiencyPrimePowerTargets S b n).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := initialDeficiencyExternalTargets S b n)
    (fun m => ∃ p ∈ externalPrimeFactors S m, p ^ 2 ∣ m)
  simpa [initialDeficiencySimpleExternalTargets,
    initialDeficiencyPrimePowerTargets, Nat.add_comm] using hsplit.symm
theorem initial_deficiency_eq_externalFreeWeight_add_simple_add_primePower
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) :
    deficiency n (initialAssignment S b) =
      initialDeficiencyExternalFreeWeight S b n +
        (initialDeficiencySimpleExternalTargets S b n).card +
          (initialDeficiencyPrimePowerTargets S b n).card := by
  rw [initial_deficiency_eq_externalFreeWeight_add_externalTargets,
    initialDeficiencyExternalTargets_card_eq_simple_add_primePower]
  omega
theorem initialDeficiencyExternalTargets_even_and_switchedHits_zero
    {S : Finset ℕ} {b : ℕ → ℕ} {n m : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ s ≤ n)
    (htwo : 2 ∉ S) (hn : 2 ≤ n)
    (hm : m ∈ initialDeficiencyExternalTargets S b n) :
    2 ∣ m ∧ switchedHits S b m = 0 := by
  have hinterval := (Finset.mem_filter.mp hm).1
  obtain ⟨hone, hmn⟩ := Finset.mem_Icc.mp hinterval
  have hcoverage := initialDeficiencyExternalTargets_coverage_eq_one hm
  have hcard := initialDeficiencyExternalTargets_external_card_eq_one hm
  have hledger := initialAssignment_coverage_eq_parity_add_switched_add_external
    (S := S) (b := b) hsupport htwo hone hmn hn
  rw [hcoverage, hcard] at hledger
  have hmiss : switchedHits S b m = 0 := by omega
  have hnotodd : m % 2 ≠ 1 := by
    intro hodd
    simp [hodd] at hledger
  have hmod : m % 2 = 0 := by
    have hlt := Nat.mod_lt m (by norm_num : 0 < 2)
    omega
  exact ⟨Nat.dvd_of_mod_eq_zero hmod, hmiss⟩
theorem initialDeficiencySimpleExternalTargets_factorization_eq_one
    {S : Finset ℕ} {b : ℕ → ℕ} {n m p : ℕ}
    (hm : m ∈ initialDeficiencySimpleExternalTargets S b n)
    (hp : p ∈ externalPrimeFactors S m) :
    m.factorization p = 1 := by
  obtain ⟨hexternal, hnotpower⟩ := Finset.mem_filter.mp hm
  obtain ⟨hinterval, _, _⟩ := Finset.mem_filter.mp hexternal
  have hmpos := (Finset.mem_Icc.mp hinterval).1
  obtain ⟨hfactor, _, _⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hfactor
  have hdiv := Nat.dvd_of_mem_primeFactors hfactor
  have hpositive := hprime.factorization_pos_of_dvd (by omega : m ≠ 0) hdiv
  have hnotlarge : ¬ 2 ≤ m.factorization p := by
    intro hlarge
    exact hnotpower
      ⟨p, hp, (hprime.pow_dvd_iff_le_factorization (by omega)).mpr hlarge⟩
  omega
theorem initialDeficiencySimpleExternalTargets_smooth_prime_representation
    {S : Finset ℕ} {b : ℕ → ℕ} {n m : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ s ≤ n)
    (htwo : 2 ∉ S) (hn : 2 ≤ n)
    (hm : m ∈ initialDeficiencySimpleExternalTargets S b n) :
    ∃ c p : ℕ,
      deficiencySmoothCoefficient S c ∧ p.Prime ∧ p ≠ 2 ∧ p ∉ S ∧
        ¬ p ∣ c ∧ m = c * p ∧ switchedHits S b m = 0 := by
  obtain ⟨hexternal, _⟩ := Finset.mem_filter.mp hm
  obtain ⟨hinterval, hdeficient, hnonempty⟩ := Finset.mem_filter.mp hexternal
  obtain ⟨hmpos, hmn⟩ := Finset.mem_Icc.mp hinterval
  obtain ⟨p, hp⟩ := hnonempty
  obtain ⟨hfactor, hpnotwo, hpnotS⟩ := Finset.mem_filter.mp hp
  have hpprime := Nat.prime_of_mem_primeFactors hfactor
  have hfactorization :=
    initialDeficiencySimpleExternalTargets_factorization_eq_one hm hp
  let c : ℕ := m / p ^ m.factorization p
  have hcpos : 0 < c := Nat.ordCompl_pos p (by omega)
  have hnotdiv : ¬ p ∣ c := Nat.not_dvd_ordCompl hpprime (by omega)
  have hrepr : m = c * p := by
    have hproduct := Nat.ordProj_mul_ordCompl_eq_self m p
    simpa [c, hfactorization, Nat.mul_comm] using hproduct.symm
  obtain ⟨hmeven, hmiss⟩ :=
    initialDeficiencyExternalTargets_even_and_switchedHits_zero
      hsupport htwo hn hexternal
  have hceven : 2 ∣ c := by
    rw [hrepr] at hmeven
    rcases Nat.prime_two.dvd_mul.mp hmeven with hc | hprime
    · exact hc
    · have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpprime).mp hprime
      exact False.elim (hpnotwo heq.symm)
  have hcsmooth : deficiencySmoothCoefficient S c := by
    refine ⟨hcpos, hceven, ?_⟩
    intro q hqprime hqdiv
    by_cases hqnotwo : q = 2
    · exact Or.inl hqnotwo
    · by_cases hqS : q ∈ S
      · exact Or.inr hqS
      · have hqm : q ∣ m := by
          rw [hrepr]
          exact dvd_mul_of_dvd_left hqdiv p
        have hqfactor : q ∈ m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqprime, hqm, by omega⟩
        have hqexternal : q ∈ externalPrimeFactors S m :=
          Finset.mem_filter.mpr ⟨hqfactor, hqnotwo, hqS⟩
        have heq := deficient_external_prime_factor_unique
          (S := S) (b := b) hmpos hmn hdeficient hqexternal hp
        subst q
        exact False.elim (hnotdiv hqdiv)
  exact ⟨c, p, hcsmooth, hpprime, hpnotwo, hpnotS, hnotdiv, hrepr, hmiss⟩
noncomputable def initialDeficiencySmoothCoreFamily
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 n).product
    (Finset.range (∏ s ∈ S, s))).filter
      (admissibleSmoothDeficiencyCore S b)
theorem initialDeficiencySmoothCoreFamily_admissible
    {S : Finset ℕ} {b : ℕ → ℕ} {n : ℕ} {v : ℕ × ℕ}
    (hv : v ∈ initialDeficiencySmoothCoreFamily S b n) :
    admissibleSmoothDeficiencyCore S b v := by
  classical
  exact (Finset.mem_filter.mp hv).2
theorem initialDeficiencySimpleExternalTargets_subset_smoothCoreUnion
    (S : Finset ℕ) (b : ℕ → ℕ) {n : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ s ≤ n)
    (htwo : 2 ∉ S) (hn : 2 ≤ n) :
    initialDeficiencySimpleExternalTargets S b n ⊆
      (initialDeficiencySmoothCoreFamily S b n).biUnion
        fun v => smoothDeficiencyTargets S v.1 v.2 n := by
  classical
  intro m hm
  have hexternal := (Finset.mem_filter.mp hm).1
  have hinterval := (Finset.mem_filter.mp hexternal).1
  obtain ⟨hmpos, hmn⟩ := Finset.mem_Icc.mp hinterval
  obtain ⟨c, p, hcsmooth, hpprime, hpnotwo, hpnotS, _hnotdiv,
      hrepr, hmiss⟩ :=
    initialDeficiencySimpleExternalTargets_smooth_prime_representation
      hsupport htwo hn hm
  let W : ℕ := ∏ s ∈ S, s
  have hWpos : 0 < W := by
    dsimp [W]
    exact Finset.prod_pos fun s hs => (hsupport s hs).1.pos
  have hpnotdiv : ¬ p ∣ W := by
    intro hdiv
    exact hpnotS
      (prime_mem_of_dvd_support_product hpprime
        (fun s hs => (hsupport s hs).1) hdiv)
  have hpcoprime : Nat.Coprime p W :=
    hpprime.coprime_iff_not_dvd.mpr hpnotdiv
  let r : ℕ := p % W
  have hrlt : r < W := Nat.mod_lt p hWpos
  have hrcoprime : Nat.Coprime r W := by
    change Nat.gcd r W = 1
    have hgcd : Nat.gcd p W = Nat.gcd (p % W) W := by
      rw [Nat.gcd_comm p W, Nat.gcd_rec]
    exact hgcd.symm.trans hpcoprime
  have hcmiss : switchedHits S b (c * r) = 0 := by
    have hmod : (c * r) % W = (c * p) % W := by
      simp [r, Nat.mul_mod]
    have heq := switchedHits_eq_of_mod_product_eq (S := S) (b := b) hmod
    rw [heq, ← hrepr]
    exact hmiss
  have hc_le : c ≤ n := by
    have hdiv : c ∣ m := by
      refine ⟨p, ?_⟩
      exact hrepr
    exact (Nat.le_of_dvd (by omega) hdiv).trans hmn
  have hcoremem : (c, r) ∈ initialDeficiencySmoothCoreFamily S b n := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨hcsmooth.1, hc_le⟩,
        Finset.mem_range.mpr hrlt⟩
    · exact ⟨hcsmooth, hrlt, hrcoprime, hcmiss⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(c, r), hcoremem, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨p, ?_, hrepr.symm⟩
  apply Finset.mem_erase.mpr
  refine ⟨hpnotwo, Finset.mem_filter.mpr ?_⟩
  refine ⟨Finset.mem_Icc.mpr ⟨hpprime.one_le, ?_⟩,
    hpprime, ?_⟩
  · apply (Nat.le_div_iff_mul_le hcsmooth.1).mpr
    simpa [Nat.mul_comm, ← hrepr] using hmn
  · simp [r, W]
theorem smoothCoreUnion_subset_initialDeficiencySimpleExternalTargets
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) :
    ((initialDeficiencySmoothCoreFamily S b n).biUnion
      fun v => smoothDeficiencyTargets S v.1 v.2 n) ⊆
        initialDeficiencySimpleExternalTargets S b n := by
  classical
  intro m hm
  obtain ⟨v, hv, htarget⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨hsmooth, _hr, hcoprime, hmiss⟩ :=
    initialDeficiencySmoothCoreFamily_admissible hv
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp htarget
  subst m
  obtain ⟨hpnotwo, hpnotS⟩ := smoothDeficiencyPrimeStratum_external hcoprime hp
  have hpbase := (Finset.mem_erase.mp hp).2
  obtain ⟨hpinterval, hpprime, _hpresidue⟩ := Finset.mem_filter.mp hpbase
  obtain ⟨hppos, hpbound⟩ := Finset.mem_Icc.mp hpinterval
  have htargetpos : 0 < v.1 * p := Nat.mul_pos hsmooth.1 hpprime.pos
  have htargetbound : v.1 * p ≤ n := by
    have hbound := (Nat.le_div_iff_mul_le hsmooth.1).mp hpbound
    simpa [Nat.mul_comm] using hbound
  have hactualmiss := smoothDeficiencyPrimeStratum_switchedHits_zero hp hmiss
  have hcoverage := initialAssignment_even_smooth_prime_coverage_general
    (n := n) hsmooth hpprime hactualmiss
  have hfactor : p ∈ (v.1 * p).primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hpprime, dvd_mul_left p v.1, (ne_of_gt htargetpos)⟩
  have hpexternal : p ∈ externalPrimeFactors S (v.1 * p) :=
    Finset.mem_filter.mpr ⟨hfactor, hpnotwo, hpnotS⟩
  have hexternal : v.1 * p ∈ initialDeficiencyExternalTargets S b n := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨htargetpos, htargetbound⟩,
      by omega, ⟨p, hpexternal⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨hexternal, ?_⟩
  rintro ⟨q, hq, hpower⟩
  have heqprime := deficient_external_prime_factor_unique
    (S := S) (b := b) htargetpos htargetbound (by omega) hq hpexternal
  subst q
  have hnotdiv : ¬ p ∣ v.1 := by
    intro hdiv
    rcases hsmooth.2.2 p hpprime hdiv with htwo | hsupport
    · exact hpnotwo htwo
    · exact hpnotS hsupport
  obtain ⟨k, hk⟩ := hpower
  have hcancel : v.1 * p = (p * k) * p := by
    calc
      v.1 * p = p ^ 2 * k := hk
      _ = (p * k) * p := by simp only [pow_two]; ac_rfl
  have hcore : v.1 = p * k := Nat.mul_right_cancel hpprime.pos hcancel
  exact hnotdiv ⟨k, hcore⟩
theorem initialDeficiencySimpleExternalTargets_eq_smoothCoreUnion
    (S : Finset ℕ) (b : ℕ → ℕ) {n : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ s ≤ n)
    (htwo : 2 ∉ S) (hn : 2 ≤ n) :
    initialDeficiencySimpleExternalTargets S b n =
      (initialDeficiencySmoothCoreFamily S b n).biUnion
        fun v => smoothDeficiencyTargets S v.1 v.2 n := by
  apply Finset.Subset.antisymm
  · exact initialDeficiencySimpleExternalTargets_subset_smoothCoreUnion
      S b hsupport htwo hn
  · exact smoothCoreUnion_subset_initialDeficiencySimpleExternalTargets S b n
noncomputable def initialDeficiencyMainPrimeStratumCount
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ v ∈ initialDeficiencySmoothCoreFamily S b n,
    (smoothDeficiencyPrimeStratum S v.1 v.2 n).card
theorem initialDeficiencySimpleExternalTargets_card_eq_mainPrimeStratumCount
    (S : Finset ℕ) (b : ℕ → ℕ) {n : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ s ≤ n)
    (htwo : 2 ∉ S) (hn : 2 ≤ n) :
    (initialDeficiencySimpleExternalTargets S b n).card =
      initialDeficiencyMainPrimeStratumCount S b n := by
  classical
  let F := initialDeficiencySmoothCoreFamily S b n
  let targets : (ℕ × ℕ) → Finset ℕ :=
    fun v => smoothDeficiencyTargets S v.1 v.2 n
  have hdisjoint : (↑F : Set (ℕ × ℕ)).PairwiseDisjoint targets := by
    intro v hv v' hv' hne
    obtain ⟨_hsmooth, hr, hcoprime, _hmiss⟩ :=
      initialDeficiencySmoothCoreFamily_admissible hv
    obtain ⟨hsmooth', hr', _hcoprime', _hmiss'⟩ :=
      initialDeficiencySmoothCoreFamily_admissible hv'
    exact smoothDeficiencyTargets_disjoint hsmooth' hr hr' hcoprime hne
  rw [initialDeficiencySimpleExternalTargets_eq_smoothCoreUnion
    S b hsupport htwo hn, Finset.card_biUnion hdisjoint]
  unfold initialDeficiencyMainPrimeStratumCount
  apply Finset.sum_congr rfl
  intro v hv
  exact smoothDeficiencyTargets_card S v.1 v.2 n
    (initialDeficiencySmoothCoreFamily_admissible hv).1.1
theorem initial_deficiency_eq_externalFreeWeight_add_mainPrimeStratum_add_primePower
    (S : Finset ℕ) (b : ℕ → ℕ) {n : ℕ}
    (hsupport : ∀ s ∈ S, s.Prime ∧ s ≤ n)
    (htwo : 2 ∉ S) (hn : 2 ≤ n) :
    deficiency n (initialAssignment S b) =
      initialDeficiencyExternalFreeWeight S b n +
        initialDeficiencyMainPrimeStratumCount S b n +
          (initialDeficiencyPrimePowerTargets S b n).card := by
  rw [initial_deficiency_eq_externalFreeWeight_add_simple_add_primePower,
    initialDeficiencySimpleExternalTargets_card_eq_mainPrimeStratumCount
      S b hsupport htwo hn]
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
theorem initialDeficiencyPrimePowerTargets_smooth_prime_power_representation
    {S : Finset ℕ} {b : ℕ → ℕ} {n m : ℕ}
    (hm : m ∈ initialDeficiencyPrimePowerTargets S b n) :
    ∃ c p k : ℕ,
      0 < c ∧ c.primeFactors ⊆ insert 2 S ∧
        p.Prime ∧ p ≠ 2 ∧ p ∉ S ∧ ¬ p ∣ c ∧
          2 ≤ k ∧ m = c * p ^ k ∧ p ≤ n.sqrt ∧ k ≤ Nat.log 2 n := by
  obtain ⟨hexternal, p, hp, hsquare⟩ := Finset.mem_filter.mp hm
  obtain ⟨hinterval, hdeficient, _⟩ := Finset.mem_filter.mp hexternal
  obtain ⟨hmpos, hmn⟩ := Finset.mem_Icc.mp hinterval
  obtain ⟨hfactor, hpnotwo, hpnotS⟩ := Finset.mem_filter.mp hp
  have hpprime := Nat.prime_of_mem_primeFactors hfactor
  let k : ℕ := m.factorization p
  let c : ℕ := m / p ^ m.factorization p
  have hcpos : 0 < c := Nat.ordCompl_pos p (by omega)
  have hnotdiv : ¬ p ∣ c := Nat.not_dvd_ordCompl hpprime (by omega)
  have hrepr : m = c * p ^ k := by
    have hproduct := Nat.ordProj_mul_ordCompl_eq_self m p
    simpa [c, k, Nat.mul_comm] using hproduct.symm
  have hlarge : 2 ≤ k :=
    (hpprime.pow_dvd_iff_le_factorization (by omega)).mp hsquare
  have hcsmooth : c.primeFactors ⊆ insert 2 S := by
    intro q hqfactor
    have hqprime := Nat.prime_of_mem_primeFactors hqfactor
    have hqdiv := Nat.dvd_of_mem_primeFactors hqfactor
    by_cases hqtwo : q = 2
    · simp [hqtwo]
    · by_cases hqS : q ∈ S
      · exact Finset.mem_insert_of_mem hqS
      · have hqm : q ∣ m := by
          rw [hrepr]
          exact dvd_mul_of_dvd_left hqdiv _
        have hqfactor_m : q ∈ m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqprime, hqm, by omega⟩
        have hqexternal : q ∈ externalPrimeFactors S m :=
          Finset.mem_filter.mpr ⟨hqfactor_m, hqtwo, hqS⟩
        have heq := deficient_external_prime_factor_unique
          (S := S) (b := b) hmpos hmn hdeficient hqexternal hp
        subst q
        exact False.elim (hnotdiv hqdiv)
  have hpsquare : p ^ 2 ≤ n :=
    (Nat.le_of_dvd hmpos hsquare).trans hmn
  have hpsqrt : p ≤ n.sqrt := Nat.le_sqrt'.mpr hpsquare
  have hpow : 2 ^ k ≤ n := by
    calc
      2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hpprime.two_le k
      _ ≤ c * p ^ k := Nat.le_mul_of_pos_left _ hcpos
      _ = m := hrepr.symm
      _ ≤ n := hmn
  have hklog : k ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) hpow
  exact ⟨c, p, k, hcpos, hcsmooth, hpprime, hpnotwo, hpnotS,
    hnotdiv, hlarge, hrepr, hpsqrt, hklog⟩
theorem initialDeficiencyPrimePowerTargets_subset_smooth_power_image
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) :
    initialDeficiencyPrimePowerTargets S b n ⊆
      (((supportSmoothNumbersUpTo (insert 2 S) n ×ˢ
          Finset.range (n.sqrt + 1)) ×ˢ
            Finset.range (Nat.log 2 n + 1)).image
              fun v : (ℕ × ℕ) × ℕ => v.1.1 * v.1.2 ^ v.2) := by
  intro m hm
  obtain ⟨c, p, k, hcpos, hcsmooth, hpprime, _, _, _, _, hrepr, hpsqrt, hklog⟩ :=
    initialDeficiencyPrimePowerTargets_smooth_prime_power_representation hm
  have hmn := (Finset.mem_Icc.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2
  have hcn : c ≤ n := by
    calc
      c ≤ c * p ^ k := Nat.le_mul_of_pos_right _ (pow_pos hpprime.pos _)
      _ = m := hrepr.symm
      _ ≤ n := hmn
  apply Finset.mem_image.mpr
  refine ⟨((c, p), k), ?_, hrepr.symm⟩
  simp only [Finset.mem_product, Finset.mem_range]
  refine ⟨⟨?_, by omega⟩, by omega⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcpos, hcn⟩, hcsmooth⟩
theorem initialDeficiencyPrimePowerTargets_card_le_smooth_mul_sqrt_mul_log
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) :
    (initialDeficiencyPrimePowerTargets S b n).card ≤
      (supportSmoothNumbersUpTo (insert 2 S) n).card *
        (n.sqrt + 1) * (Nat.log 2 n + 1) := by
  calc
    (initialDeficiencyPrimePowerTargets S b n).card ≤
        (((supportSmoothNumbersUpTo (insert 2 S) n ×ˢ
            Finset.range (n.sqrt + 1)) ×ˢ
              Finset.range (Nat.log 2 n + 1)).image
                fun v : (ℕ × ℕ) × ℕ => v.1.1 * v.1.2 ^ v.2).card :=
      Finset.card_le_card
        (initialDeficiencyPrimePowerTargets_subset_smooth_power_image S b n)
    _ ≤ ((supportSmoothNumbersUpTo (insert 2 S) n ×ˢ
          Finset.range (n.sqrt + 1)) ×ˢ
            Finset.range (Nat.log 2 n + 1)).card :=
      Finset.card_image_le
    _ = _ := by simp [Finset.card_product, Nat.mul_assoc]
theorem supportSmoothNumbersUpTo_card_le_rpow_euler
    (S : Finset ℕ) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ((supportSmoothNumbersUpTo S n).card : ℝ) ≤
      (n : ℝ) ^ a *
        (∏ p ∈ S with p.Prime, (1 - (p : ℝ) ^ (-a))⁻¹) := by
  let F := supportSmoothNumbersUpTo S n
  have hsmooth : ∀ m ∈ F, m ∈ Nat.factoredNumbers S := by
    intro m hm
    obtain ⟨hinterval, hsupport⟩ := Finset.mem_filter.mp hm
    exact Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
      ⟨by have := (Finset.mem_Icc.mp hinterval).1; omega, hsupport⟩
  let embedding : {m : ℕ // m ∈ F} ↪ Nat.factoredNumbers S :=
    ⟨fun m => ⟨m, hsmooth m m.property⟩, by
      intro m m' heq
      apply Subtype.ext
      exact congrArg (fun x : Nat.factoredNumbers S => (x : ℕ)) heq⟩
  let lifted := F.attach.map embedding
  have hsum :
      (∑ m ∈ lifted, (((m : ℕ) : ℝ)) ^ (-a)) =
        ∑ m ∈ F, (m : ℝ) ^ (-a) := by
    dsimp [lifted]
    rw [Finset.sum_map]
    change (∑ m ∈ F.attach, ((m.val : ℝ)) ^ (-a)) = _
    exact Finset.sum_attach F fun m => (m : ℝ) ^ (-a)
  have hmass :
      (∑ m ∈ F, (m : ℝ) ^ (-a)) ≤
        ∏ p ∈ S with p.Prime, (1 - (p : ℝ) ^ (-a))⁻¹ := by
    rw [← hsum, ← supportSmooth_reciprocal_rpow_tsum S ha]
    exact (supportSmooth_reciprocal_rpow_summable S ha).sum_le_tsum
      lifted fun m _ => Real.rpow_nonneg (by positivity) _
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcompare :
      (F.card : ℝ) * (n : ℝ) ^ (-a) ≤
        ∑ m ∈ F, (m : ℝ) ^ (-a) := by
    calc
      (F.card : ℝ) * (n : ℝ) ^ (-a) =
          ∑ _m ∈ F, (n : ℝ) ^ (-a) := by simp
      _ ≤ ∑ m ∈ F, (m : ℝ) ^ (-a) := by
        apply Finset.sum_le_sum
        intro m hm
        obtain ⟨hinterval, _⟩ := Finset.mem_filter.mp hm
        obtain ⟨hmpos, hmn⟩ := Finset.mem_Icc.mp hinterval
        apply Real.rpow_le_rpow_of_nonpos
          (by exact_mod_cast hmpos) (by exact_mod_cast hmn)
        linarith
  have hcancel : (n : ℝ) ^ a * (n : ℝ) ^ (-a) = 1 := by
    rw [← Real.rpow_add hnreal]
    simp
  change (F.card : ℝ) ≤ _
  calc
    (F.card : ℝ) =
        ((n : ℝ) ^ a * (n : ℝ) ^ (-a)) * (F.card : ℝ) := by
      rw [hcancel, one_mul]
    _ = (n : ℝ) ^ a * ((F.card : ℝ) * (n : ℝ) ^ (-a)) := by ring
    _ ≤ (n : ℝ) ^ a *
        (∏ p ∈ S with p.Prime, (1 - (p : ℝ) ^ (-a))⁻¹) :=
      mul_le_mul_of_nonneg_left (hcompare.trans hmass)
        (Real.rpow_nonneg hnreal.le a)
theorem initialDeficiencyPrimePowerTargets_card_le_three_quarters_log
    (S : Finset ℕ) (b : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ((initialDeficiencyPrimePowerTargets S b n).card : ℝ) ≤
      (4 / Real.log 2) *
        (∏ p ∈ insert 2 S with p.Prime,
          (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹) *
        (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (n : ℝ) := by
  let T := insert 2 S
  let C : ℝ :=
    ∏ p ∈ T with p.Prime, (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹
  have hnpos : 0 < n := by omega
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hnone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogtwo : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogmono : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogpos : 0 < Real.log (n : ℝ) := hlogtwo.trans_le hlogmono
  have hC : 0 ≤ C := by
    dsimp [C]
    rw [← supportSmooth_reciprocal_rpow_tsum T (by norm_num : 0 < (1 / 4 : ℝ))]
    exact tsum_nonneg fun m => Real.rpow_nonneg (by positivity) _
  have hcore :
      ((supportSmoothNumbersUpTo T n).card : ℝ) ≤
        (n : ℝ) ^ (1 / 4 : ℝ) * C :=
    supportSmoothNumbersUpTo_card_le_rpow_euler T (by norm_num) hnpos
  have hrootone : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.one_le_sqrt.mpr hnone
  have hrootnat : (n.sqrt : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.nat_sqrt_le_real_sqrt
  have hroot :
      (n.sqrt : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    linarith
  have hbinary := Real.natLog_le_logb n 2
  simp only [Real.logb, Nat.cast_ofNat] at hbinary
  have hone_log : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlogtwo).mpr (by simpa using hlogmono)
  have hlog :
      (Nat.log 2 n : ℝ) + 1 ≤
        2 * (Real.log (n : ℝ) / Real.log 2) := by
    linarith
  have hfinite :
      ((initialDeficiencyPrimePowerTargets S b n).card : ℝ) ≤
        ((supportSmoothNumbersUpTo T n).card : ℝ) *
          ((n.sqrt : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) := by
    exact_mod_cast
      initialDeficiencyPrimePowerTargets_card_le_smooth_mul_sqrt_mul_log S b n
  have hpow :
      (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) =
        (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hnreal]
    congr 1
    norm_num
  change ((initialDeficiencyPrimePowerTargets S b n).card : ℝ) ≤
    (4 / Real.log 2) * C * (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (n : ℝ)
  calc
    ((initialDeficiencyPrimePowerTargets S b n).card : ℝ) ≤
        ((supportSmoothNumbersUpTo T n).card : ℝ) *
          ((n.sqrt : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) := hfinite
    _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ) * C) *
          (2 * (n : ℝ) ^ (1 / 2 : ℝ)) *
          (2 * (Real.log (n : ℝ) / Real.log 2)) := by
      gcongr
    _ = (4 / Real.log 2) * C *
          ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) *
          Real.log (n : ℝ) := by ring
    _ = _ := by rw [hpow]
theorem log_sq_div_quarter_rpow_nat_tendsto_zero :
    Tendsto
      (fun n : ℕ =>
        Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ))
      atTop (nhds 0) := by
  have hreal :=
    (isLittleO_log_rpow_rpow_atTop 2
      (by norm_num : 0 < (1 / 4 : ℝ))).tendsto_div_nhds_zero
  have hnat := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, Real.rpow_two] using hnat
theorem initialDeficiencyPrimePowerTargets_normalized_tendsto_zero
    (S : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto
      (fun n : ℕ =>
        ((initialDeficiencyPrimePowerTargets S b n).card : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop (nhds 0) := by
  let C : ℝ := (4 / Real.log 2) *
    (∏ p ∈ insert 2 S with p.Prime,
      (1 - (p : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹)
  have hupper : Tendsto
      (fun n : ℕ =>
        C * (Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ)))
      atTop (nhds 0) := by
    simpa using log_sq_div_quarter_rpow_nat_tendsto_zero.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnone : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnone
    have hquarter : 0 < (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos hnreal _
    have hcard :=
      initialDeficiencyPrimePowerTargets_card_le_three_quarters_log S b hn
    change ((initialDeficiencyPrimePowerTargets S b n).card : ℝ) ≤
      C * (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (n : ℝ) at hcard
    have hpow :
        (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) =
          (n : ℝ) := by
      rw [← Real.rpow_add hnreal]
      norm_num
    have hratio :
        (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) =
          1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
      apply (div_eq_div_iff hnreal.ne' hquarter.ne').mpr
      simpa using hpow
    calc
      ((initialDeficiencyPrimePowerTargets S b n).card : ℝ) /
          ((n : ℝ) / Real.log (n : ℝ)) ≤
        (C * (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (n : ℝ)) /
          ((n : ℝ) / Real.log (n : ℝ)) := by
          exact (div_le_div_iff_of_pos_right (div_pos hnreal hlog)).mpr hcard
      _ = C * Real.log (n : ℝ) ^ 2 *
          ((n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ)) := by
          field_simp
      _ = C * (Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [hratio]
          ring
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
theorem truncatedDyadicDeficiencyCoefficient_le_one (E : ℕ) :
    truncatedDyadicDeficiencyCoefficient E ≤ 1 := by
  have hbase : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hshift : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k + 1)) := by
    simpa [pow_succ] using hbase.mul_right ((2 : ℝ)⁻¹)
  have hbound := hshift.sum_le_tsum (Finset.range E)
    (fun k hk => by positivity)
  rw [dyadic_deficiency_coefficient_tsum] at hbound
  exact hbound
theorem truncatedDyadicDeficiencyCoefficient_nonneg (E : ℕ) :
    0 ≤ truncatedDyadicDeficiencyCoefficient E := by
  unfold truncatedDyadicDeficiencyCoefficient
  exact Finset.sum_nonneg fun k hk => by positivity
theorem truncatedSmoothDeficiencySelector_le_one
    (s E : ℕ) (hs : 1 < s) :
    truncatedSmoothDeficiencySelector s E ≤ 1 := by
  have hsreal : (1 : ℝ) < s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := lt_trans (by norm_num) hsreal
  have hbase : Summable (fun e : ℕ => ((s : ℝ)⁻¹) ^ e) :=
    summable_geometric_of_lt_one (by positivity)
      ((inv_lt_one₀ hspos).mpr hsreal)
  have hshift : Summable (fun e : ℕ => ((s : ℝ)⁻¹) ^ (e + 1)) := by
    simpa [pow_succ] using hbase.mul_right ((s : ℝ)⁻¹)
  have hbound := hshift.sum_le_tsum (Finset.range E)
    (fun e he => by positivity)
  have hnormalized := deficiency_local_selector_eq_one s hs
  unfold truncatedSmoothDeficiencySelector
  linarith
theorem truncatedSmoothDeficiencySelector_nonneg
    (s E : ℕ) (hs : 1 < s) :
    0 ≤ truncatedSmoothDeficiencySelector s E := by
  have hsreal : (1 : ℝ) < s := by exact_mod_cast hs
  have hstwo : (2 : ℝ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
  unfold truncatedSmoothDeficiencySelector
  apply add_nonneg
  · exact div_nonneg (by linarith) (by linarith)
  · exact Finset.sum_nonneg fun e he => by positivity
theorem truncatedInitialDeficiencyCoefficient_le_one
    (S : Finset ℕ) (E : ℕ)
    (hsupport : ∀ s ∈ S, 1 < s) :
    truncatedInitialDeficiencyCoefficient S E ≤ 1 := by
  have hdyadic := truncatedDyadicDeficiencyCoefficient_le_one E
  have hdyadic_nonneg := truncatedDyadicDeficiencyCoefficient_nonneg E
  have hproduct :
      (∏ s ∈ S, truncatedSmoothDeficiencySelector s E) ≤ 1 := by
    exact Finset.prod_le_one
      (fun s hs => truncatedSmoothDeficiencySelector_nonneg s E (hsupport s hs))
      (fun s hs => truncatedSmoothDeficiencySelector_le_one s E (hsupport s hs))
  have hproduct_nonneg :
      0 ≤ (∏ s ∈ S, truncatedSmoothDeficiencySelector s E) :=
    Finset.prod_nonneg fun s hs =>
      truncatedSmoothDeficiencySelector_nonneg s E (hsupport s hs)
  unfold truncatedInitialDeficiencyCoefficient
  nlinarith
theorem deficiencySmoothCoefficient_eq_smoothRectangleCore
    {S : Finset ℕ} {c : ℕ}
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : 2 ∉ S)
    (hc : deficiencySmoothCoefficient S c) :
    c = smoothRectangleCore S (c.factorization 2 - 1)
      (fun p : {p : ℕ // p ∈ S} => c.factorization p) := by
  classical
  let k : ℕ := c.factorization 2 - 1
  let v : {p : ℕ // p ∈ S} → ℕ := fun p => c.factorization p
  have hcore := smoothRectangleCore_smooth S k v hsupport
  apply Nat.eq_of_factorization_eq (ne_of_gt hc.1) (ne_of_gt hcore.1)
  intro q
  by_cases hqprime : q.Prime
  · by_cases hqtwo : q = 2
    · subst q
      rw [smoothRectangleCore_factorization_two S k v hsupport hodd]
      have hpositive := Nat.prime_two.factorization_pos_of_dvd
        (ne_of_gt hc.1) hc.2.1
      dsimp [k]
      omega
    · by_cases hqS : q ∈ S
      · let q' : {p : ℕ // p ∈ S} := ⟨q, hqS⟩
        have heq := smoothRectangleCore_factorization_support
          S k v q' hsupport hodd
        exact heq.symm
      · have hcnot : ¬ q ∣ c := by
          intro hdiv
          rcases hc.2.2 q hqprime hdiv with htwo | hmem
          · exact hqtwo htwo
          · exact hqS hmem
        have hcorenot : ¬ q ∣ smoothRectangleCore S k v := by
          intro hdiv
          rcases hcore.2.2 q hqprime hdiv with htwo | hmem
          · exact hqtwo htwo
          · exact hqS hmem
        rw [Nat.factorization_eq_zero_of_not_dvd hcnot,
          Nat.factorization_eq_zero_of_not_dvd hcorenot]
  · rw [Nat.factorization_eq_zero_of_not_prime c hqprime,
      Nat.factorization_eq_zero_of_not_prime
        (smoothRectangleCore S k v) hqprime]
theorem admissibleSmoothDeficiencyCoreFamily_subset_rectangle
    (S : Finset ℕ) (b : ℕ → ℕ) (F : Finset (ℕ × ℕ))
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : 2 ∉ S)
    (hfamily : ∀ v ∈ F, admissibleSmoothDeficiencyCore S b v) :
    F ⊆ smoothRectangleFamily S b (F.sup Prod.fst) := by
  classical
  intro u hu
  obtain ⟨hsmooth, hr, hcoprime, hmiss⟩ := hfamily u hu
  let E : ℕ := F.sup Prod.fst
  let k : ℕ := u.1.factorization 2 - 1
  let v : {p : ℕ // p ∈ S} → ℕ := fun p => u.1.factorization p
  have hcore : u.1 = smoothRectangleCore S k v :=
    deficiencySmoothCoefficient_eq_smoothRectangleCore hsupport hodd hsmooth
  have hcorebound : u.1 ≤ E := Finset.le_sup (f := Prod.fst) hu
  have hklt : k < E := by
    have hfactor := Nat.factorization_lt 2 (ne_of_gt hsmooth.1)
    dsimp [k]
    omega
  have hvbound : v ∈ smoothRectangleExponentVectors S E := by
    unfold smoothRectangleExponentVectors
    apply Fintype.mem_piFinset.mpr
    intro p
    apply Finset.mem_range.mpr
    have hfactor := Nat.factorization_lt (p : ℕ) (ne_of_gt hsmooth.1)
    dsimp [v]
    omega
  unfold smoothRectangleFamily
  apply Finset.mem_image.mpr
  refine ⟨((k, v), u.2), ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_product.mpr
        exact ⟨Finset.mem_range.mpr hklt, hvbound⟩
      · exact Finset.mem_range.mpr hr
    · constructor
      · exact hcoprime
      · rw [← hcore]
        exact hmiss
  · exact Prod.ext hcore.symm rfl
theorem admissibleSmoothDeficiencyCoreFamily_weight_le_one
    (S : Finset ℕ) (b : ℕ → ℕ) (F : Finset (ℕ × ℕ))
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p)
    (hfamily : ∀ v ∈ F, admissibleSmoothDeficiencyCore S b v) :
    (∑ v ∈ F,
      (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * ((v.1 : ℝ)⁻¹)) ≤ 1 := by
  classical
  let E : ℕ := F.sup Prod.fst
  have hsubset := admissibleSmoothDeficiencyCoreFamily_subset_rectangle
    S b F hsupport hodd hfamily
  calc
    (∑ v ∈ F,
      (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * ((v.1 : ℝ)⁻¹)) ≤
      ∑ v ∈ smoothRectangleFamily S b E,
        (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * ((v.1 : ℝ)⁻¹) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
          intro v hv hnot
          positivity
    _ = truncatedInitialDeficiencyCoefficient S E :=
      smoothRectangleFamily_weight_eq S b E hsupport hodd hb
    _ ≤ 1 := truncatedInitialDeficiencyCoefficient_le_one S E
      (fun p hp => (hsupport p hp).one_lt)
theorem initialDeficiencySmoothCoreFamily_weight_le_one
    (S : Finset ℕ) (b : ℕ → ℕ) (n : ℕ)
    (hsupport : ∀ p ∈ S, p.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ p ∈ S, Nat.Coprime (b p) p) :
    (∑ v ∈ initialDeficiencySmoothCoreFamily S b n,
      (1 / (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * ((v.1 : ℝ)⁻¹)) ≤ 1 :=
  admissibleSmoothDeficiencyCoreFamily_weight_le_one S b
    (initialDeficiencySmoothCoreFamily S b n) hsupport hodd hb
    (fun _v hv => initialDeficiencySmoothCoreFamily_admissible hv)
end Erdos689
end

section
open Filter
open scoped BigOperators Topology Nat.Prime
namespace Erdos689
theorem primeCounting_le_endpoint (n : ℕ) :
    Nat.primeCounting n ≤ n := by
  calc
    Nat.primeCounting n = (Nat.primesLE n).card :=
      (Nat.primesLE_card_eq_primeCounting n).symm
    _ ≤ (Finset.Icc 1 n).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hple, hpprime⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hpprime.one_le, hple⟩
    _ = n := by simp
theorem smoothDeficiencyPrimeStratum_subset_primesLE
    (S : Finset ℕ) (c r n : ℕ) :
    smoothDeficiencyPrimeStratum S c r n ⊆
      Nat.primesLE (n / c) := by
  intro p hp
  obtain ⟨_, hfilter⟩ := Finset.mem_erase.mp hp
  obtain ⟨hinterval, hprime, _⟩ := Finset.mem_filter.mp hfilter
  exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hinterval).2, hprime⟩
theorem smoothDeficiencyPrimeStratum_card_le_primeCounting
    (S : Finset ℕ) (c r n : ℕ) :
    (smoothDeficiencyPrimeStratum S c r n).card ≤
      Nat.primeCounting (n / c) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_le_card
    (smoothDeficiencyPrimeStratum_subset_primesLE S c r n)
theorem smoothCorePair_prime_sum_le_residue_mul
    (S : Finset ℕ) (G : Finset (ℕ × ℕ)) (W n : ℕ)
    (hresidue : ∀ v ∈ G, v.2 < W) :
    (∑ v ∈ G, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) ≤
      W * ∑ c ∈ G.image Prod.fst, Nat.primeCounting (n / c) := by
  classical
  calc
    (∑ v ∈ G, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) ≤
        ∑ v ∈ G, Nat.primeCounting (n / v.1) := by
          apply Finset.sum_le_sum
          intro v _
          exact smoothDeficiencyPrimeStratum_card_le_primeCounting
            S v.1 v.2 n
    _ ≤ ∑ v ∈ (G.image Prod.fst).product (Finset.range W),
          Nat.primeCounting (n / v.1) := by
          apply Finset.sum_le_sum_of_subset
          intro v hv
          apply Finset.mem_product.mpr
          exact ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩,
            Finset.mem_range.mpr (hresidue v hv)⟩
    _ = ∑ c ∈ G.image Prod.fst,
          ∑ _r ∈ Finset.range W, Nat.primeCounting (n / c) :=
          Finset.sum_product (G.image Prod.fst) (Finset.range W)
            (fun v => Nat.primeCounting (n / v.1))
    _ = W * ∑ c ∈ G.image Prod.fst,
          Nat.primeCounting (n / c) := by
          simp [Finset.mul_sum]
theorem prime_sum_le_endpoint_mass (F : Finset ℕ) (n : ℕ) :
    ((∑ c ∈ F, Nat.primeCounting (n / c)) : ℝ) ≤
      (n : ℝ) * ∑ c ∈ F, (c : ℝ)⁻¹ := by
  calc
    ((∑ c ∈ F, Nat.primeCounting (n / c)) : ℝ) =
        ∑ c ∈ F, (Nat.primeCounting (n / c) : ℝ) := by rfl
    _ ≤ ∑ c ∈ F, ((n / c : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro c _
          exact_mod_cast primeCounting_le_endpoint (n / c)
    _ ≤ ∑ c ∈ F, (n : ℝ) / (c : ℝ) := by
          apply Finset.sum_le_sum
          intro c _
          exact Nat.cast_div_le
    _ = (n : ℝ) * ∑ c ∈ F, (c : ℝ)⁻¹ := by
          simp [div_eq_mul_inv, Finset.mul_sum]
theorem supportSmooth_prime_sum_rankin_tail
    (T F : Finset ℕ) (n : ℕ) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθone : θ < 1)
    (hsmooth : ∀ c ∈ F, c ∈ Nat.factoredNumbers T)
    (hlarge : ∀ c ∈ F, R ≤ (c : ℝ)) :
    ((∑ c ∈ F, Nat.primeCounting (n / c)) : ℝ) ≤
      (n : ℝ) * R ^ (-θ) *
        (∏ p ∈ T with p.Prime,
          (1 - (p : ℝ) ^ (-(1 - θ)))⁻¹) := by
  have htail := supportSmooth_reciprocal_rankin_tail_finset
    T F hR hθ hθone hsmooth hlarge
  calc
    ((∑ c ∈ F, Nat.primeCounting (n / c)) : ℝ) ≤
        (n : ℝ) * ∑ c ∈ F, (c : ℝ)⁻¹ :=
      prime_sum_le_endpoint_mass F n
    _ ≤ (n : ℝ) *
          (R ^ (-θ) *
            (∏ p ∈ T with p.Prime,
              (1 - (p : ℝ) ^ (-(1 - θ)))⁻¹)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring
theorem smoothCorePair_prime_sum_rankin_tail
    (S T : Finset ℕ) (G : Finset (ℕ × ℕ)) (W n : ℕ) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθone : θ < 1)
    (hresidue : ∀ v ∈ G, v.2 < W)
    (hsmooth : ∀ v ∈ G, v.1 ∈ Nat.factoredNumbers T)
    (hlarge : ∀ v ∈ G, R ≤ (v.1 : ℝ)) :
    ((∑ v ∈ G, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) ≤
      (W : ℝ) * (n : ℝ) * R ^ (-θ) *
        (∏ p ∈ T with p.Prime,
          (1 - (p : ℝ) ^ (-(1 - θ)))⁻¹) := by
  classical
  let cores := G.image Prod.fst
  have hcoresmooth : ∀ c ∈ cores, c ∈ Nat.factoredNumbers T := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    exact hsmooth v hv
  have hcorelarge : ∀ c ∈ cores, R ≤ (c : ℝ) := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    exact hlarge v hv
  have hpair := smoothCorePair_prime_sum_le_residue_mul S G W n hresidue
  have hcore := supportSmooth_prime_sum_rankin_tail
    T cores n hR hθ hθone hcoresmooth hcorelarge
  calc
    ((∑ v ∈ G, (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) ≤
        ((W * ∑ c ∈ cores, Nat.primeCounting (n / c) : ℕ) : ℝ) := by
          exact_mod_cast hpair
    _ = (W : ℝ) * ((∑ c ∈ cores, Nat.primeCounting (n / c)) : ℝ) := by
          push_cast
          rfl
    _ ≤ (W : ℝ) *
          ((n : ℝ) * R ^ (-θ) *
            (∏ p ∈ T with p.Prime,
              (1 - (p : ℝ) ^ (-(1 - θ)))⁻¹)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = _ := by ring
theorem smoothCorePair_large_prime_sum_normalized_tendsto_zero
    (S T : Finset ℕ) (G : ℕ → Finset (ℕ × ℕ)) (W : ℕ)
    (hresidue : ∀ n v, v ∈ G n → v.2 < W)
    (hsmooth : ∀ n v, v ∈ G n → v.1 ∈ Nat.factoredNumbers T)
    (hlarge : ∀ n v, v ∈ G n →
      Real.sqrt (n : ℝ) ≤ (v.1 : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        ((∑ v ∈ G n,
          (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
            ((n : ℝ) / Real.log n))
      atTop (nhds 0) := by
  let C : ℝ :=
    ∏ p ∈ T with p.Prime,
      (1 - (p : ℝ) ^ (-(1 - (1 / 2 : ℝ))))⁻¹
  have hvanish :=
    (isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hupper :
      Tendsto
        (fun n : ℕ =>
          ((W : ℝ) * C) *
            (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)))
        atTop (nhds 0) := by
    simpa [Function.comp_def] using hvanish.const_mul ((W : ℝ) * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : 1 < n)
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnreal : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : 1 < n)
    have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (by norm_num) hnreal
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
    have hden : 0 < (n : ℝ) / Real.log n := div_pos hnpos hlog
    have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
    have htail := smoothCorePair_prime_sum_rankin_tail
      S T (G n) W n hroot
        (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
        (hresidue n) (hsmooth n) (hlarge n)
    have hsqrtpower :
        Real.sqrt (n : ℝ) ^ (-(1 / 2 : ℝ)) =
          ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos.le]
      norm_num
      rw [Real.rpow_neg (by positivity)]
    calc
      ((∑ v ∈ G n,
          (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
            ((n : ℝ) / Real.log n) ≤
        ((W : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) ^ (-(1 / 2 : ℝ)) * C) /
            ((n : ℝ) / Real.log n) := by
          apply (div_le_div_iff_of_pos_right hden).mpr
          exact htail
      _ = ((W : ℝ) * C) *
            (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [hsqrtpower]
          field_simp
theorem primeCounting_div_uniform_sqrt_chebyshev :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℕ,
      0 < c → (c : ℝ) ≤ Real.sqrt (n : ℝ) →
        (Nat.primeCounting (n / c) : ℝ) ≤
          (2 * (Real.log 4 + 1)) *
            ((n : ℝ) / Real.log n) * (c : ℝ)⁻¹ := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le
      (by norm_num : (0 : ℝ) < 1))
  have hroot_eventually :
      ∀ᶠ n : ℕ in atTop, max A 2 ≤ Real.sqrt (n : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop (max A 2))
  filter_upwards [hroot_eventually] with n hn c hc hcle
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hroot_two : (2 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (le_max_right A 2).trans hn
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hsquare : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt hnnonneg
  have hnreal : (1 : ℝ) < (n : ℝ) := by nlinarith
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (by norm_num) hnreal
  have hrootpos : (0 : ℝ) < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 hnpos
  have hquotient :
      Real.sqrt (n : ℝ) ≤ (n : ℝ) / (c : ℝ) := by
    apply (le_div_iff₀ hcpos).mpr
    calc
      Real.sqrt (n : ℝ) * (c : ℝ) ≤
          Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left hcle hrootpos.le
      _ = (n : ℝ) := Real.mul_self_sqrt hnnonneg
  have hthreshold : A ≤ (n : ℝ) / (c : ℝ) :=
    ((le_max_left A 2).trans hn).trans hquotient
  have hchebyshev := hA ((n : ℝ) / (c : ℝ)) hthreshold
  rw [Nat.floor_div_eq_div] at hchebyshev
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
  have hlogquotient :
      Real.log (n : ℝ) / 2 ≤ Real.log ((n : ℝ) / (c : ℝ)) := by
    rw [← Real.log_sqrt hnnonneg]
    exact Real.log_le_log hrootpos hquotient
  have hconstant : 0 < Real.log 4 + 1 := by
    have hfour : (0 : ℝ) < Real.log 4 :=
      Real.log_pos (by norm_num)
    linarith
  calc
    (Nat.primeCounting (n / c) : ℝ) ≤
        (Real.log 4 + 1) * ((n : ℝ) / (c : ℝ)) /
          Real.log ((n : ℝ) / (c : ℝ)) := hchebyshev
    _ ≤ (Real.log 4 + 1) * ((n : ℝ) / (c : ℝ)) /
          (Real.log (n : ℝ) / 2) := by
      apply div_le_div_of_nonneg_left
        (mul_nonneg hconstant.le (div_nonneg hnnonneg hcpos.le))
        (by positivity) hlogquotient
    _ = (2 * (Real.log 4 + 1)) *
          ((n : ℝ) / Real.log n) * (c : ℝ)⁻¹ := by
      field_simp
theorem smoothCorePair_middle_prime_sum_eventually_le
    (S T : Finset ℕ) (G : ℕ → Finset (ℕ × ℕ)) (W : ℕ)
    {R : ℝ} (hR : 0 < R)
    (hresidue : ∀ n v, v ∈ G n → v.2 < W)
    (hsmooth : ∀ n v, v ∈ G n → v.1 ∈ Nat.factoredNumbers T)
    (hlarge : ∀ n v, v ∈ G n → R ≤ (v.1 : ℝ))
    (hsmall : ∀ n v, v ∈ G n → (v.1 : ℝ) ≤ Real.sqrt (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ((∑ v ∈ G n,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
          ((n : ℝ) / Real.log n) ≤
        (W : ℝ) * (2 * (Real.log 4 + 1)) * R ^ (-(1 / 2 : ℝ)) *
          (∏ p ∈ T with p.Prime,
            (1 - (p : ℝ) ^ (-(1 - (1 / 2 : ℝ))))⁻¹) := by
  classical
  filter_upwards [primeCounting_div_uniform_sqrt_chebyshev,
    eventually_ge_atTop 2] with n hchebyshev hn
  let cores := (G n).image Prod.fst
  have hnreal : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : 1 < n)
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (by norm_num) hnreal
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
  have hden : 0 < (n : ℝ) / Real.log n := div_pos hnpos hlog
  have hconstant : 0 < 2 * (Real.log 4 + 1) := by
    have hfour : (0 : ℝ) < Real.log 4 :=
      Real.log_pos (by norm_num)
    nlinarith
  have hcoresmooth : ∀ c ∈ cores, c ∈ Nat.factoredNumbers T := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    exact hsmooth n v hv
  have hcorelarge : ∀ c ∈ cores, R ≤ (c : ℝ) := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    exact hlarge n v hv
  have hcoresmall : ∀ c ∈ cores, (c : ℝ) ≤ Real.sqrt (n : ℝ) := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    exact hsmall n v hv
  have hprime :
      ((∑ c ∈ cores, Nat.primeCounting (n / c)) : ℝ) ≤
        (2 * (Real.log 4 + 1)) *
          ((n : ℝ) / Real.log n) * ∑ c ∈ cores, (c : ℝ)⁻¹ := by
    calc
      ((∑ c ∈ cores, Nat.primeCounting (n / c)) : ℝ) =
          ∑ c ∈ cores, (Nat.primeCounting (n / c) : ℝ) := by rfl
      _ ≤ ∑ c ∈ cores,
          (2 * (Real.log 4 + 1)) *
            ((n : ℝ) / Real.log n) * (c : ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro c hc
          exact hchebyshev c
            (Nat.pos_of_ne_zero (hcoresmooth c hc).1)
            (hcoresmall c hc)
      _ = _ := by rw [Finset.mul_sum]
  have htail := supportSmooth_reciprocal_rankin_tail_finset
    T cores hR (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hcoresmooth hcorelarge
  have hpair := smoothCorePair_prime_sum_le_residue_mul
    S (G n) W n (hresidue n)
  have hpairreal :
      ((∑ v ∈ G n,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) ≤
          (W : ℝ) *
            ((∑ c ∈ cores, Nat.primeCounting (n / c)) : ℝ) := by
    exact_mod_cast hpair
  have hcount :
      ((∑ v ∈ G n,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) ≤
        (W : ℝ) * (2 * (Real.log 4 + 1)) *
          ((n : ℝ) / Real.log n) *
            (R ^ (-(1 / 2 : ℝ)) *
              (∏ p ∈ T with p.Prime,
                (1 - (p : ℝ) ^ (-(1 - (1 / 2 : ℝ))))⁻¹)) := by
    calc
      ((∑ v ∈ G n,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) ≤
          (W : ℝ) *
            ((∑ c ∈ cores, Nat.primeCounting (n / c)) : ℝ) := hpairreal
      _ ≤ (W : ℝ) *
          ((2 * (Real.log 4 + 1)) *
            ((n : ℝ) / Real.log n) * ∑ c ∈ cores, (c : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hprime (by positivity)
      _ ≤ (W : ℝ) *
          ((2 * (Real.log 4 + 1)) *
            ((n : ℝ) / Real.log n) *
              (R ^ (-(1 / 2 : ℝ)) *
                (∏ p ∈ T with p.Prime,
                  (1 - (p : ℝ) ^ (-(1 - (1 / 2 : ℝ))))⁻¹))) := by
        apply mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htail
            (mul_nonneg hconstant.le hden.le))
          (by positivity)
      _ = _ := by ring
  calc
    ((∑ v ∈ G n,
      (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
        ((n : ℝ) / Real.log n) ≤
      ((W : ℝ) * (2 * (Real.log 4 + 1)) *
        ((n : ℝ) / Real.log n) *
          (R ^ (-(1 / 2 : ℝ)) *
            (∏ p ∈ T with p.Prime,
              (1 - (p : ℝ) ^ (-(1 - (1 / 2 : ℝ))))⁻¹))) /
                ((n : ℝ) / Real.log n) :=
      (div_le_div_iff_of_pos_right hden).mpr hcount
    _ = (W : ℝ) * (2 * (Real.log 4 + 1)) * R ^ (-(1 / 2 : ℝ)) *
          (∏ p ∈ T with p.Prime,
            (1 - (p : ℝ) ^ (-(1 - (1 / 2 : ℝ))))⁻¹) := by
      field_simp
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
noncomputable def initialDeficiencySmallCoreFamily
    (S : Finset ℕ) (b : ℕ → ℕ) (n R : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (initialDeficiencySmoothCoreFamily S b n).filter
    fun v => v.1 ≤ R
noncomputable def initialDeficiencyMiddleCoreFamily
    (S : Finset ℕ) (b : ℕ → ℕ) (n R : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (initialDeficiencySmoothCoreFamily S b n).filter
    fun v => R < v.1 ∧ (v.1 : ℝ) < Real.sqrt (n : ℝ)
noncomputable def initialDeficiencyLargeCoreFamily
    (S : Finset ℕ) (b : ℕ → ℕ) (n R : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (initialDeficiencySmoothCoreFamily S b n).filter
    fun v => R < v.1 ∧ Real.sqrt (n : ℝ) ≤ (v.1 : ℝ)
theorem initialDeficiencySmallCoreFamily_eq_fixed
    (S : Finset ℕ) (b : ℕ → ℕ) {n R : ℕ} (hRn : R ≤ n) :
    initialDeficiencySmallCoreFamily S b n R =
      initialDeficiencySmoothCoreFamily S b R := by
  classical
  ext ⟨c, r⟩
  change
    (c, r) ∈ (initialDeficiencySmoothCoreFamily S b n).filter
      (fun v => v.1 ≤ R) ↔
      (c, r) ∈ initialDeficiencySmoothCoreFamily S b R
  constructor
  · intro hv
    obtain ⟨hbase, hcutoff⟩ := Finset.mem_filter.mp hv
    change (c, r) ∈
      ((Finset.Icc 1 n).product (Finset.range (∏ s ∈ S, s))).filter
        (admissibleSmoothDeficiencyCore S b) at hbase
    obtain ⟨hpair, hadmissible⟩ := Finset.mem_filter.mp hbase
    obtain ⟨hcore, hresidue⟩ := Finset.mem_product.mp hpair
    have hpositive := (Finset.mem_Icc.mp hcore).1
    change (c, r) ∈
      ((Finset.Icc 1 R).product (Finset.range (∏ s ∈ S, s))).filter
        (admissibleSmoothDeficiencyCore S b)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpositive, hcutoff⟩, hresidue⟩,
        hadmissible⟩
  · intro hv
    change (c, r) ∈
      ((Finset.Icc 1 R).product (Finset.range (∏ s ∈ S, s))).filter
        (admissibleSmoothDeficiencyCore S b) at hv
    obtain ⟨hpair, hadmissible⟩ := Finset.mem_filter.mp hv
    obtain ⟨hcore, hresidue⟩ := Finset.mem_product.mp hpair
    obtain ⟨hpositive, hcutoff⟩ := Finset.mem_Icc.mp hcore
    apply Finset.mem_filter.mpr
    constructor
    · change (c, r) ∈
        ((Finset.Icc 1 n).product (Finset.range (∏ s ∈ S, s))).filter
          (admissibleSmoothDeficiencyCore S b)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hpositive, hcutoff.trans hRn⟩, hresidue⟩,
            hadmissible⟩
    · exact hcutoff
theorem initialDeficiencyMainPrimeStratumCount_eq_small_add_middle_add_large
    (S : Finset ℕ) (b : ℕ → ℕ) (n R : ℕ) :
    initialDeficiencyMainPrimeStratumCount S b n =
      (∑ v ∈ initialDeficiencySmallCoreFamily S b n R,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) +
      (∑ v ∈ initialDeficiencyMiddleCoreFamily S b n R,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) +
      (∑ v ∈ initialDeficiencyLargeCoreFamily S b n R,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) := by
  classical
  let F := initialDeficiencySmoothCoreFamily S b n
  let f : ℕ × ℕ → ℕ :=
    fun v => (smoothDeficiencyPrimeStratum S v.1 v.2 n).card
  have hfirst := Finset.sum_filter_add_sum_filter_not
    F (fun v : ℕ × ℕ => v.1 ≤ R) f
  have hsecond := Finset.sum_filter_add_sum_filter_not
    (F.filter fun v : ℕ × ℕ => ¬ v.1 ≤ R)
    (fun v : ℕ × ℕ => (v.1 : ℝ) < Real.sqrt (n : ℝ)) f
  have hsmall :
      F.filter (fun v : ℕ × ℕ => v.1 ≤ R) =
        initialDeficiencySmallCoreFamily S b n R := rfl
  have hmiddle :
      (F.filter fun v : ℕ × ℕ => ¬ v.1 ≤ R).filter
        (fun v : ℕ × ℕ => (v.1 : ℝ) < Real.sqrt (n : ℝ)) =
        initialDeficiencyMiddleCoreFamily S b n R := by
    ext v
    simp [initialDeficiencyMiddleCoreFamily, F, and_assoc]
  have hlarge :
      (F.filter fun v : ℕ × ℕ => ¬ v.1 ≤ R).filter
        (fun v : ℕ × ℕ => ¬ (v.1 : ℝ) < Real.sqrt (n : ℝ)) =
        initialDeficiencyLargeCoreFamily S b n R := by
    ext v
    simp [initialDeficiencyLargeCoreFamily, F, and_assoc]
  change (∑ v ∈ F, f v) = _
  rw [← hfirst, ← hsecond, hsmall, hmiddle, hlarge]
  simp [f, Nat.add_assoc]
theorem initialDeficiencySmallCoreFamily_eventual_normalized_le_one_add (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ) (R : ℕ)
    (hsupport : ∀ s ∈ S, s.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ s ∈ S, Nat.Coprime (b s) s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((∑ v ∈ initialDeficiencySmallCoreFamily S b n R,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
          ((n : ℝ) / Real.log n) ≤ 1 + ε := by
  let F := initialDeficiencySmoothCoreFamily S b R
  have hfamily : ∀ v ∈ F, admissibleSmoothDeficiencyCore S b v :=
    fun _ hv => initialDeficiencySmoothCoreFamily_admissible hv
  have hlimit := (finiteSmoothDeficiencyFamily_asymptotic (hOMAStop1 := hOMAStop1))
    S b F hsupport hfamily
  have hmass := initialDeficiencySmoothCoreFamily_weight_le_one
    S b R hsupport hodd hb
  have hstrict :
      (∑ v ∈ F,
        (1 / (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
          ((v.1 : ℝ)⁻¹)) < 1 + ε := by
    change (∑ v ∈ initialDeficiencySmoothCoreFamily S b R,
      (1 / (((∏ s ∈ S, s).totient : ℕ) : ℝ)) *
        ((v.1 : ℝ)⁻¹)) < 1 + ε
    linarith
  have hevent := (tendsto_order.mp hlimit).2 (1 + ε) hstrict
  filter_upwards [hevent, eventually_ge_atTop R] with n hn hRn
  rw [initialDeficiencySmallCoreFamily_eq_fixed S b hRn]
  exact le_of_lt hn
theorem initialDeficiencyLargeCoreFamily_normalized_tendsto_zero
    (S : Finset ℕ) (b : ℕ → ℕ) (R : ℕ) :
    Tendsto
      (fun n : ℕ =>
        ((∑ v ∈ initialDeficiencyLargeCoreFamily S b n R,
          (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
            ((n : ℝ) / Real.log n))
      atTop (nhds 0) := by
  apply smoothCorePair_large_prime_sum_normalized_tendsto_zero
    S (insert 2 S)
    (fun n => initialDeficiencyLargeCoreFamily S b n R)
    (∏ s ∈ S, s)
  · intro n v hv
    have hbase := (Finset.mem_filter.mp hv).1
    exact (initialDeficiencySmoothCoreFamily_admissible hbase).2.1
  · intro n v hv
    have hbase := (Finset.mem_filter.mp hv).1
    exact deficiencySmoothCoefficient_mem_factoredNumbers
      (initialDeficiencySmoothCoreFamily_admissible hbase).1
  · intro n v hv
    exact (Finset.mem_filter.mp hv).2.2
def InitialDeficiencyMiddleCoreUniformlyNegligible
    (S : Finset ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ,
    ∀ᶠ n : ℕ in atTop,
      ((∑ v ∈ initialDeficiencyMiddleCoreFamily S b n R,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
          ((n : ℝ) / Real.log n) ≤ ε
theorem initialDeficiencyMiddleCoreUniformlyNegligible
    (S : Finset ℕ) (b : ℕ → ℕ) :
    InitialDeficiencyMiddleCoreUniformlyNegligible S b := by
  intro ε hε
  let W : ℕ := ∏ s ∈ S, s
  let E : ℝ :=
    ∏ p ∈ insert 2 S with p.Prime,
      (1 - (p : ℝ) ^ (-(1 - (1 / 2 : ℝ))))⁻¹
  let K : ℝ := (W : ℝ) * (2 * (Real.log 4 + 1)) * E
  have hdecay : Tendsto
      (fun R : ℕ => K * (R : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (nhds 0) := by
    have hreal := tendsto_rpow_neg_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hnat := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using hnat.const_mul K
  have hsmall := (tendsto_order.mp hdecay).2 ε hε
  have hboth :
      ∀ᶠ R : ℕ in atTop,
        0 < R ∧ K * (R : ℝ) ^ (-(1 / 2 : ℝ)) < ε :=
    (eventually_gt_atTop 0).and hsmall
  obtain ⟨R, hRpos, hRsmall⟩ := hboth.exists
  refine ⟨R, ?_⟩
  have hRreal : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos
  let G : ℕ → Finset (ℕ × ℕ) :=
    fun n => initialDeficiencyMiddleCoreFamily S b n R
  have hresidue : ∀ n v, v ∈ G n → v.2 < W := by
    intro n v hv
    have hbase := (Finset.mem_filter.mp hv).1
    exact (initialDeficiencySmoothCoreFamily_admissible hbase).2.1
  have hsmooth : ∀ n v, v ∈ G n →
      v.1 ∈ Nat.factoredNumbers (insert 2 S) := by
    intro n v hv
    have hbase := (Finset.mem_filter.mp hv).1
    exact deficiencySmoothCoefficient_mem_factoredNumbers
      (initialDeficiencySmoothCoreFamily_admissible hbase).1
  have hlarge : ∀ n v, v ∈ G n → (R : ℝ) ≤ (v.1 : ℝ) := by
    intro n v hv
    exact_mod_cast (Nat.le_of_lt (Finset.mem_filter.mp hv).2.1)
  have hupper : ∀ n v, v ∈ G n →
      (v.1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    intro n v hv
    exact le_of_lt (Finset.mem_filter.mp hv).2.2
  have hbound := smoothCorePair_middle_prime_sum_eventually_le
    S (insert 2 S) G W hRreal hresidue hsmooth hlarge hupper
  filter_upwards [hbound] with n hn
  calc
    ((∑ v ∈ initialDeficiencyMiddleCoreFamily S b n R,
        (smoothDeficiencyPrimeStratum S v.1 v.2 n).card) : ℝ) /
          ((n : ℝ) / Real.log n) ≤
      (W : ℝ) * (2 * (Real.log 4 + 1)) *
        (R : ℝ) ^ (-(1 / 2 : ℝ)) * E := hn
    _ = K * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [K]
      ring
    _ ≤ ε := le_of_lt hRsmall
theorem initialDeficiencyMainPrimeStratum_eventual_normalized_le_one_add (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ s ∈ S, s.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ s ∈ S, Nat.Coprime (b s) s)
    (hmiddle : InitialDeficiencyMiddleCoreUniformlyNegligible S b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (initialDeficiencyMainPrimeStratumCount S b n : ℝ) /
        ((n : ℝ) / Real.log n) ≤ 1 + ε := by
  obtain ⟨R, hmid⟩ := hmiddle (ε / 3) (by linarith)
  have hsmall := (initialDeficiencySmallCoreFamily_eventual_normalized_le_one_add (hOMAStop1 := hOMAStop1))
    S b R hsupport hodd hb (by linarith : 0 < ε / 3)
  have hlarge_limit := initialDeficiencyLargeCoreFamily_normalized_tendsto_zero
    S b R
  have hlarge := (tendsto_order.mp hlarge_limit).2
    (ε / 3) (by linarith : (0 : ℝ) < ε / 3)
  filter_upwards [hsmall, hmid, hlarge] with n hs hm hl
  rw [initialDeficiencyMainPrimeStratumCount_eq_small_add_middle_add_large
    S b n R]
  push_cast
  rw [add_div, add_div]
  linarith
theorem initial_deficiency_asymptotic_of_middleCoreUniformlyNegligible (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ s ∈ S, s.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ s ∈ S, Nat.Coprime (b s) s)
    (hmiddle : InitialDeficiencyMiddleCoreUniformlyNegligible S b) :
    Tendsto
      (fun n : ℕ =>
        (deficiency n (initialAssignment S b) : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop (nhds 1) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    have hε : 0 < (1 - x) / 2 := by linarith
    have hlower := (initial_deficiency_eventual_one_lower (hOMAStop1 := hOMAStop1))
      S b hsupport hodd hb ((1 - x) / 2) hε
    filter_upwards [hlower] with n hn
    linarith
  · intro x hx
    have hε : 0 < (x - 1) / 3 := by linarith
    have hmain := (initialDeficiencyMainPrimeStratum_eventual_normalized_le_one_add (hOMAStop1 := hOMAStop1))
      S b hsupport hodd hb hmiddle hε
    have hfree := (tendsto_order.mp
      (initialDeficiencyExternalFreeWeight_normalized_tendsto_zero S b)).2
        ((x - 1) / 3) hε
    have hpower := (tendsto_order.mp
      (initialDeficiencyPrimePowerTargets_normalized_tendsto_zero S b)).2
        ((x - 1) / 3) hε
    filter_upwards [hmain, hfree, hpower,
      eventually_ge_atTop (S.sup id), eventually_ge_atTop 2]
      with n hm hf hp hsupport_large hn
    have havailable : ∀ s ∈ S, s.Prime ∧ s ≤ n := by
      intro s hs
      exact ⟨hsupport s hs,
        (Finset.le_sup (f := @id ℕ) hs).trans hsupport_large⟩
    rw [initial_deficiency_eq_externalFreeWeight_add_mainPrimeStratum_add_primePower
      S b havailable hodd hn]
    push_cast
    rw [add_div, add_div]
    linarith
theorem initial_deficiency_asymptotic (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ s ∈ S, s.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ s ∈ S, Nat.Coprime (b s) s) :
    Tendsto
      (fun n : ℕ =>
        (deficiency n (initialAssignment S b) : ℝ) /
          ((n : ℝ) / Real.log n))
      atTop (nhds 1) :=
  (initial_deficiency_asymptotic_of_middleCoreUniformlyNegligible (hOMAStop1 := hOMAStop1))
    S b hsupport hodd hb
    (initialDeficiencyMiddleCoreUniformlyNegligible S b)
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
theorem initial_deficiency_eventual_one_upper (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hsupport : ∀ s ∈ S, s.Prime)
    (hodd : 2 ∉ S)
    (hb : ∀ s ∈ S, Nat.Coprime (b s) s)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((deficiency n (initialAssignment S b) : ℕ) : ℝ) /
        ((n : ℝ) / Real.log n) ≤ 1 + ε := by
  have hlimit := (initial_deficiency_asymptotic (hOMAStop1 := hOMAStop1)) S b hsupport hodd hb
  have hstrict : (1 : ℝ) < 1 + ε := by linarith
  filter_upwards [(tendsto_order.mp hlimit).2 (1 + ε) hstrict] with n hn
  exact le_of_lt hn
theorem officialStatement_of_dense_support_edge_and_degree (hOMAStop1 : _root_.OMAStop1)
    (S : Finset ℕ) (b : ℕ → ℕ) (J : ℕ)
    (τ ell c C : ℝ)
    (hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s)
    (hb : ∀ s ∈ S, Nat.Coprime (b s) s)
    (htau_positive : 0 < τ) (hell : 0 < ell)
    (hcutoff : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ)
    (hc : 0 < c) (hC : 0 < C)
    (htsmall : c * ell / (3 * C) < 1)
    (htau : τ < (c * ell / (3 * C)) / 10)
    (hdensity :
      1 - (c * ell / (3 * C)) / 10 < manuscriptRobustDensity S b J)
    (hedges : ∀ᶠ n : ℕ in atTop,
      c * manuscriptRobustDensity S b J * ell * (n : ℝ) ^ 2 /
          (Real.log n) ^ 3 ≤
        ((robustManuscriptEdges S b n J τ ell).card : ℝ))
    (hdegree : ∀ᶠ n : ℕ in atTop,
      actualManuscriptDegreeAtMost S b J n τ ell
        (C * n / (Real.log n) ^ 2)) :
    OfficialStatement := by
  have hodd : 2 ∉ S := by
    intro htwo
    have hlarge := (hsupport 2 htwo).2
    omega
  exact (officialStatement_of_dense_support_analytic_rates (hOMAStop1 := hOMAStop1))
    S b J τ ell c C hsupport htau_positive hell hcutoff hc hC
    htsmall htau hdensity hedges hdegree
    ((initial_deficiency_eventual_one_upper (hOMAStop1 := hOMAStop1)) S b
      (fun s hs => (hsupport s hs).1) hodd hb)
end Erdos689
end

section
open Filter
open scoped BigOperators Topology
namespace Erdos689
theorem officialStatement_of_uniform_edge_and_two_form_degree (hOMAStop1 : _root_.OMAStop1)
    (hedge : UniformRobustManuscriptEdgeLowerBound)
    (hdegree : FixedModulusTwoFormDegreeBound) :
    OfficialStatement := by
  classical
  obtain ⟨c, hc, hedge⟩ := hedge
  obtain ⟨C, hC, hdegree⟩ := hdegree
  let ell : ℝ := min (1 / 40) (3 * C / (20 * c))
  have hell : 0 < ell := by
    dsimp [ell]
    exact lt_min (by norm_num) (by positivity)
  have hell_small : ell ≤ (1 / 40 : ℝ) := by
    dsimp [ell]
    exact min_le_left _ _
  have hell_capacity : ell ≤ 3 * C / (20 * c) := by
    dsimp [ell]
    exact min_le_right _ _
  let t : ℝ := c * ell / (3 * C)
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have ht_small : t ≤ (1 / 20 : ℝ) := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * C)).2
    calc
      c * ell ≤ c * (3 * C / (20 * c)) :=
        mul_le_mul_of_nonneg_left hell_capacity hc.le
      _ = (1 / 20 : ℝ) * (3 * C) := by
        field_simp [ne_of_gt hc]
  let τ : ℝ := t / 20
  have hτ : 0 < τ := by
    dsimp [τ]
    positivity
  have hτ_small : τ < t / 10 := by
    dsimp [τ]
    linarith
  have hstrip : τ + ell < (1 / 10 : ℝ) := by
    dsimp [τ]
    nlinarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / τ)
  have hJτ : (1 : ℝ) < (J : ℝ) * τ :=
    (div_lt_iff₀ hτ).mp hJ
  have hcutoff : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * τ := by
    norm_num only [Nat.cast_add, Nat.cast_one]
    nlinarith
  obtain ⟨S, hS, hS_density⟩ :=
    exists_support_actual_robust_density_gt J (by positivity : (0 : ℝ) < t / 10)
  let b : ℕ → ℕ := fun _ => 1
  have hsupport : ∀ s ∈ S, s.Prime ∧ 3 < s := by
    intro s hs
    exact ⟨(hS s hs).1,
      lt_of_le_of_lt (le_max_right J 3) (hS s hs).2⟩
  have hsupport_strong :
      ∀ s ∈ S, s.Prime ∧ 3 < s ∧ J < s ∧ b s % s ≠ 0 := by
    intro s hs
    have hlarge : max J 3 < s := (hS s hs).2
    have hthree : 3 < s := lt_of_le_of_lt (le_max_right J 3) hlarge
    refine ⟨(hS s hs).1, hthree,
      lt_of_le_of_lt (le_max_left J 3) hlarge, ?_⟩
    dsimp [b]
    rw [Nat.mod_eq_of_lt (by omega : 1 < s)]
    omega
  have hsupport_sieve :
      ∀ s ∈ S, s.Prime ∧ 3 < s ∧ b s % s ≠ 0 := by
    intro s hs
    exact ⟨(hsupport_strong s hs).1,
      (hsupport_strong s hs).2.1,
      (hsupport_strong s hs).2.2.2⟩
  have hb : ∀ s ∈ S, Nat.Coprime (b s) s := by
    intro s hs
    simp [b]
  have hdensity : 1 - t / 10 < manuscriptRobustDensity S b J := by
    simpa [manuscriptRobustDensity, b] using hS_density
  have hedges := hedge S b J τ ell hsupport_strong hτ hell hstrip
  have hdegrees := hdegree S b τ ell hsupport_sieve hτ hell hstrip
  have hactual_degree : ∀ᶠ n : ℕ in atTop,
      actualManuscriptDegreeAtMost S b J n τ ell
        (C * n / (Real.log n) ^ 2) := by
    filter_upwards [hdegrees] with n hn
    exact hn (robustManuscriptEdges S b n J τ ell)
      (fun e he => (Finset.mem_filter.mp he).2.1)
  apply (officialStatement_of_dense_support_edge_and_degree (hOMAStop1 := hOMAStop1))
    S b J τ ell c C hsupport hb hτ hell hcutoff hc hC
  · change t < 1
    linarith
  · change τ < t / 10
    exact hτ_small
  · change 1 - t / 10 < manuscriptRobustDensity S b J
    exact hdensity
  · exact hedges
  · exact hactual_degree
end Erdos689
end

/-- Step H1 of reductions/erdos-689.R1.lean: the construction (Palomar 54f2725, TwoInputAssembly433.lean:27),
with PNT in progressions threaded through as the hypothesis `hOMAStop1`. -/
theorem OMA.solution : OMA.R_erdos_689_R1.H1 := by
  intro M R hM hR h1 h2 h3
  obtain rfl : M = Erdos689.manuscriptEdge :=
    funext fun S => funext fun b => funext fun n => funext fun τ => funext fun l => funext fun e =>
      propext (hM S b n τ l e)
  obtain rfl : R = Erdos689.robustResidue :=
    funext fun S => funext fun b => funext fun J => funext fun r => propext (hR S b J r)
  exact Erdos689.officialStatement_of_uniform_edge_and_two_form_degree (hOMAStop1 := h1) h2 h3
