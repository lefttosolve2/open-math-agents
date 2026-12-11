import OMAStatements.S_oeis_a379548
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic

open OMA.S_oeis_a379548

namespace A379548Proof

section Coverage
variable (a p : ℕ → ℕ) (h0 : a 0 = 1)
  (hp : ∀ n, IsLeast {q : ℕ | q.Prime ∧ ¬ q ∣ a n} (p n))
  (hs : ∀ n, IsLeast {m : ℕ | 0 < m ∧ Squarefree m ∧ p n ∣ m ∧ ∀ i ≤ n, a i ≠ m} (a (n+1)))
include h0 hp hs

omit hp in
private lemma pos (n : ℕ) : 0 < a n := by cases n with | zero => omega | succ n => exact (hs n).1.1

omit h0 hp in
private lemma inj : Function.Injective a := by
  have h : ∀ {i j}, i < j → a i ≠ a j := fun {i j} hij => by
    cases j with | zero => omega | succ k => exact (hs k).1.2.2.2 i (by omega)
  intro i j hij; by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact h h1 hij
  · exact h h1 hij.symm

omit h0 hp in
private lemma large (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n :=
  Filter.eventually_atTop.1 <| (inj a p hs).nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop B)

omit h0 hs in
private lemma sel_odd (n : ℕ) (ho : Odd (a n)) : p n = 2 :=
  le_antisymm ((hp n).2 ⟨Nat.prime_two, by simpa using ho.not_two_dvd_nat⟩) (hp n).1.1.two_le

omit h0 hp in
private lemma qfull (q : ℕ) (hrec : ∀ N, ∃ n ≥ N, p n = q)
    (m : ℕ) (hm : 0 < m) (hms : Squarefree m) (hqm : q ∣ m) : m ∈ Set.range a := by
  by_contra h; obtain ⟨N, hN⟩ := large a p hs m; obtain ⟨n, hn, hpn⟩ := hrec N
  have := (hs n).2 ⟨hm, hms, hpn ▸ hqm, fun i _ he => h ⟨i, he⟩⟩
  have := hN (n + 1) (by omega); omega

private lemma two_rec : ∀ N, ∃ n ≥ N, p n = 2 := by
  classical
  by_contra h; simp only [not_forall, not_exists, not_and] at h; obtain ⟨N, hN⟩ := h
  let B := (Finset.range (N + 1)).sup a + 2
  have hom : ∀ m, B < m → Odd m → ∀ i, a i ≠ m := fun m hm ho i he => by
    by_cases hi : i ≤ N
    · have := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : i < N + 1)); omega
    · exact hN i (by omega) (sel_odd a p hp i (he ▸ ho))
  have hb : ∀ n ≥ N, p n ≤ B := fun n hn => by
    by_contra hbig
    have ho := (hp n).1.1.odd_of_ne_two (hN n hn)
    have := (hs n).2 ⟨(hp n).1.1.pos, (hp n).1.1.squarefree, dvd_rfl, fun i _ => hom _ (by omega) ho i⟩
    have := Nat.le_of_dvd (pos a p h0 hs (n + 1)) (hs n).1.2.2.1
    exact hN (n + 1) (by omega) (sel_odd a p hp (n + 1) ((by omega : a (n + 1) = p n) ▸ ho))
  obtain ⟨r, hrB, hr⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨K, hK⟩ := large a p hs (B * r)
  let n := max K N
  have hpB := hb n (le_max_right _ _)
  have hpo := (hp n).1.1.odd_of_ne_two (hN n (le_max_right _ _))
  have hsf := (Nat.squarefree_mul ((Nat.coprime_primes (hp n).1.1 hr).mpr (by omega))).mpr
    ⟨(hp n).1.1.squarefree, hr.squarefree⟩
  have hmB : B < p n * r := by have := Nat.le_mul_of_pos_left r (hp n).1.1.pos; omega
  have := (hs n).2 ⟨by omega, hsf, dvd_mul_right _ _,
    fun i _ => hom _ hmB (hpo.mul (hr.odd_of_ne_two (by omega))) i⟩
  have := hK (n + 1) (by omega); have := Nat.mul_le_mul_right r hpB; omega

private lemma prime_rec (q : ℕ) (hq : q.Prime) : ∀ N, ∃ n ≥ N, p n = q := by
  classical
  by_cases hq2 : q = 2
  · exact hq2 ▸ two_rec a p h0 hp hs
  have hqgt : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  intro N
  let B := (Finset.range (N + 1)).sup a + 2
  let D := primorial (q - 1)
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes (max B q + 1)
  have hm : B < D * r := by have := Nat.le_mul_of_pos_left r (show 0 < D from primorial_pos _); omega
  have hrD : ¬ r ∣ D := fun h => by have := hr.dvd_primorial_iff.mp h; omega
  have hsf := (Nat.squarefree_mul (hr.coprime_iff_not_dvd.mpr hrD).symm).mpr
    ⟨squarefree_primorial _, hr.squarefree⟩
  have hqm : ¬ q ∣ D * r := fun hd => by
    rcases hq.dvd_mul.mp hd with h | h
    · have := hq.dvd_primorial_iff.mp h; omega
    · rcases (Nat.dvd_prime hr).mp h with h | h <;> omega
  obtain ⟨i, hi⟩ := qfull a p hs 2 (two_rec a p h0 hp hs) (D * r) (by omega) hsf
    (dvd_mul_of_dvd_left (Nat.prime_two.dvd_primorial_iff.mpr (by omega)) _)
  have hiN : N < i := by
    by_contra hn
    have := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : i < N + 1)); omega
  refine ⟨i, by omega, le_antisymm ((hp i).2 ⟨hq, hi ▸ hqm⟩) ?_⟩
  by_contra hlt
  exact (hp i).1.2 (hi ▸ dvd_mul_of_dvd_left ((hp i).1.1.dvd_primorial_iff.mpr (by omega)) _)

private lemma covers : Set.range a = {m : ℕ | 0 < m ∧ Squarefree m} := by
  ext m; constructor
  · rintro ⟨n, rfl⟩
    refine ⟨pos a p h0 hs n, ?_⟩
    cases n with | zero => simp [h0] | succ n => exact (hs n).1.2.1
  · intro hm; by_cases hm1 : m = 1
    · exact ⟨0, hm1 ▸ h0⟩
    · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
      exact qfull a p hs q (prime_rec a p h0 hp hs q hq) m hm.1 hm.2 hqm

end Coverage

private lemma lp (x : ℕ) : ∃ q, q.Prime ∧ ¬ q ∣ max x 1 := by
  obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (max x 1 + 1)
  exact ⟨q, hq, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩

private lemma lf {n : ℕ} (f : Fin (n + 1) → ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ m, 0 < m ∧ Squarefree m ∧ p ∣ m ∧ ∀ i, f i ≠ m := by
  classical
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (max (Finset.univ.sup f) p + 1)
  refine ⟨p * r, Nat.mul_pos hp.pos hr.pos,
    (Nat.squarefree_mul ((Nat.coprime_primes hp hr).mpr (by omega))).mpr ⟨hp.squarefree, hr.squarefree⟩,
    dvd_mul_right _ _, fun i h => ?_⟩
  have := Finset.le_sup (f := f) (Finset.mem_univ i)
  have := Nat.le_mul_of_pos_left r hp.pos
  omega

open Classical in
private noncomputable def g : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.find (lf (fun i : Fin (n + 1) => g i.1) (Nat.find_spec (lp (g n))).1)

open Classical in
private lemma exists_greedy : ∃ a, Greedy a := by
  have hg : ∀ n, 0 < g n := fun n => by
    cases n with
    | zero => simp [g]
    | succ n => rw [g]; exact (Nat.find_spec (lf (fun i : Fin (n + 1) => g i.1) (Nat.find_spec (lp (g n))).1)).1
  refine ⟨g, by simp [g], fun n => ⟨Nat.find (lp (g n)), ?_, ?_⟩⟩
  · have hm : max (g n) 1 = g n := max_eq_left (hg n)
    exact ⟨by simpa [hm] using Nat.find_spec (lp (g n)), fun q hq => Nat.find_min' (lp (g n)) (by simpa [hm] using hq)⟩
  · rw [g]
    have hs := Nat.find_spec (lf (fun i : Fin (n + 1) => g i.1) (Nat.find_spec (lp (g n))).1)
    exact ⟨⟨hs.1, hs.2.1, hs.2.2.1, fun i hi => hs.2.2.2 ⟨i, by omega⟩⟩,
      fun m hm => Nat.find_min' _ ⟨hm.1, hm.2.1, hm.2.2.1, fun i => hm.2.2.2 i.1 (by omega)⟩⟩

end A379548Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a379548.main := by
  refine ⟨A379548Proof.exists_greedy, fun a ha => ?_⟩
  let p n := (ha.2 n).choose
  exact ⟨A379548Proof.inj a p (fun n => (ha.2 n).choose_spec.2),
    A379548Proof.covers a p ha.1 (fun n => (ha.2 n).choose_spec.1) (fun n => (ha.2 n).choose_spec.2)⟩
