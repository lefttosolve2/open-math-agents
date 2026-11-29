import OMAReductions.R_Erdos86_erdos_86_R1

/-!
# Reduction `Erdos86.erdos_86.R1.H2.R1` of step `Erdos86.erdos_86.R1.H2`

Credit: `@ryan-t-mitchell`

Reduces the sole remaining open step `Erdos86.erdos_86.R1.H2` of `R1` to two single-graph
degree-variance regimes, while proving unconditionally inside `main`:
1. Exact `Q_3` 3-star bound:
   `4 * ∑ v, d(v) * (d(v) - 1) * (d(v) - 2) ≤ n * (n - 1) * (n - 2) * 2 ^ n`,
   settling `Erdos86.erdos_86.R1.H2` unconditionally for all `δ ≥ 13 / 100` (with empty matching `t = 0`).
2. Exact optimal `Q_3` mixed degree-star inequality:
   `4 * (n - 2) * ∑ v, d(v) * (d(v) - 1) + ∑ v, d(v) * (d(v) - 1) * (d(v) - 2) ≤ 6 * (n - 1) * (n - 2) * e(H)`,
   settling the high-variance regime `V ≥ (ε / 2) * n^2 * 2^n` unconditionally for all `ε ≥ 79 / 1000`
   (eliminating nearly 40% of the high-variance range `[79/1000, 13/100)`).

Splits the remaining open range into two independent single-graph hypotheses:
- `H1`: low degree-variance regime (`V < (ε / 2) * n^2 * 2^n`, `0 < ε < 13 / 100`)
- `H2`: high degree-variance regime (`(ε / 2) * n^2 * 2^n ≤ V`, `0 < ε < 79 / 1000`)
both equipped with the proved `Q_3` 3-star bound and `Q_3` mixed degree-star inequality.
-/

open Filter SimpleGraph Finset
open scoped Classical BigOperators

namespace OMA.R_Erdos86_erdos_86_R1_H2_R1

/- ### Part 1: Coordinate flips, C4 detection, and degree counting -/

private lemma flip_invol {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    Function.update (Function.update v i (!v i)) i (!(Function.update v i (!v i) i)) = v := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Function.update_of_ne hk]

private lemma flip_comm {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) =
      Function.update (Function.update v j (!v j)) i (!Function.update v j (!v j) i) := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [Function.update_of_ne hij.symm]
  · by_cases hki : k = i
    · subst hki; simp [Function.update_of_ne hij]
    · simp [Function.update_of_ne hkj, Function.update_of_ne hki]

private lemma flip_ne_flip {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    Function.update v i (!v i) ≠ Function.update v j (!v j) := by
  intro h
  have := congrFun h i
  simp [Function.update_of_ne hij] at this

private lemma flip_two_ne_self {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) ≠ v := by
  intro h
  have := congrFun h j
  simp [Function.update_of_ne hij.symm] at this

private lemma sum_flip {n : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin n)
    (f : (Fin n → Bool) → M) :
    ∑ v : Fin n → Bool, f (Function.update v i (!v i)) = ∑ v : Fin n → Bool, f v :=
  Fintype.sum_equiv
    (Function.Involutive.toPerm (fun v : Fin n → Bool => Function.update v i (!v i))
      (fun v => flip_invol v i))
    (fun v => f (Function.update v i (!v i))) f (fun _ => rfl)

private lemma four_cycle {V : Type*} (G : SimpleGraph V) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  let f : Fin 4 → V := fun i =>
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have ne1 := ab.ne
  have ne2 := bc.ne
  have ne3 := cd.ne
  have ne4 := da.ne
  exact ⟨⟨⟨f, by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | exact ab | exact bc | exact cd | exact da
      | exact ab.symm | exact bc.symm | exact cd.symm | exact da.symm
      | exfalso; revert e; decide⟩, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]⟩⟩

private lemma no_square_of_c4_free {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    ¬ (H.Adj v (Function.update v i (!v i)) ∧
       H.Adj (Function.update v i (!v i))
         (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) ∧
       H.Adj (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j))
         (Function.update v j (!v j)) ∧
       H.Adj (Function.update v j (!v j)) v) := by
  rintro ⟨h1, h2, h3, h4⟩
  exact hfree (four_cycle H h1 h2 h3 h4 (flip_two_ne_self v hij).symm (flip_ne_flip v hij))

private lemma hypercube_adj_iff_exists_flip {n : ℕ} {v w : Fin n → Bool} :
    (hypercube n).Adj v w ↔ ∃ i : Fin n, w = Function.update v i (!v i) := by
  rw [hypercube_adj]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, ?_⟩
    funext k
    by_cases hk : k = i
    · subst hk
      have hmem : k ∈ univ.filter (fun j => v j ≠ w j) := by rw [hi]; simp
      have hne : v k ≠ w k := (mem_filter.mp hmem).2
      rw [Function.update_self]
      cases hv : v k <;> cases hw : w k <;> simp_all
    · rw [Function.update_of_ne hk]
      by_contra hne
      have hmem : k ∈ univ.filter (fun j => v j ≠ w j) :=
        mem_filter.mpr ⟨mem_univ _, Ne.symm hne⟩
      rw [hi, mem_singleton] at hmem
      exact hk hmem
  · rintro ⟨i, rfl⟩
    have hfilt : univ.filter (fun j : Fin n => v j ≠ Function.update v i (!v i) j) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hfilt, card_singleton]

private lemma degree_eq_card_flip {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (v : Fin n → Bool) :
    H.degree v = (univ.filter fun i : Fin n => H.Adj v (Function.update v i (!v i))).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun w hw =>
    Classical.choose (hypercube_adj_iff_exists_flip.mp (hH ((SimpleGraph.mem_neighborFinset H v w).mp hw))))
  · intro w hw
    have hadj : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hw
    have hspec := Classical.choose_spec (hypercube_adj_iff_exists_flip.mp (hH hadj))
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rwa [← hspec]
  · intro w1 hw1 w2 hw2 heq
    have h1 := Classical.choose_spec (hypercube_adj_iff_exists_flip.mp (hH ((SimpleGraph.mem_neighborFinset H v w1).mp hw1)))
    have h2 := Classical.choose_spec (hypercube_adj_iff_exists_flip.mp (hH ((SimpleGraph.mem_neighborFinset H v w2).mp hw2)))
    rw [h1, h2, heq]
  · intro i hi
    have hadj : H.Adj v (Function.update v i (!v i)) := (mem_filter.mp hi).2
    refine ⟨Function.update v i (!v i), (SimpleGraph.mem_neighborFinset H v _).mpr hadj, ?_⟩
    have hspec := Classical.choose_spec (hypercube_adj_iff_exists_flip.mp (hH hadj))
    by_contra hne
    exact flip_ne_flip v hne hspec.symm

private lemma sum_degree_eq_twice_ncard {n : ℕ} (H : SimpleGraph (Fin n → Bool)) :
    ∑ v : Fin n → Bool, H.degree v = 2 * H.edgeSet.ncard := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
    Set.ncard_eq_toFinset_card']
  simp

private lemma card_distinct_triples {n : ℕ} (s : Finset (Fin n)) :
    ((s ×ˢ (s ×ˢ s)).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2).card =
      s.card * (s.card - 1) * (s.card - 2) := by
  have hsplit : ((s ×ˢ (s ×ˢ s)).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2).card =
      ∑ i ∈ s, ∑ j ∈ s.erase i, ((s.erase i).erase j).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_product]
    have hfilt1 : s.filter (fun j => i ≠ j) = s.erase i := by
      ext j; simp [Finset.mem_erase, eq_comm, and_comm]
    have hsum1 : ∑ x ∈ s, ∑ y ∈ s, (if i ≠ x ∧ x ≠ y ∧ i ≠ y then (1 : ℕ) else 0) =
        ∑ x ∈ s.erase i, ∑ y ∈ s, (if x ≠ y ∧ i ≠ y then (1 : ℕ) else 0) := by
      rw [← hfilt1, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hix : i = x
      · subst hix; simp
      · simp [hix]
    rw [hsum1]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.card_filter]
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hsplit]
  have hinner : ∀ i ∈ s, ∀ j ∈ s.erase i, ((s.erase i).erase j).card = s.card - 2 := by
    intro i hi j hj
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]; omega
  have hmid : ∀ i ∈ s, (∑ j ∈ s.erase i, ((s.erase i).erase j).card) = (s.card - 1) * (s.card - 2) := by
    intro i hi
    rw [Finset.sum_congr rfl (hinner i hi), Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hi]
  rw [Finset.sum_congr rfl hmid, Finset.sum_const, smul_eq_mul, mul_assoc]

/- ### Part 2: Exact local Q_3 bounds (3-star bound and mixed degree-star bound) -/

private lemma g_val (d : ℕ) (hd : d ≤ 3) :
    (if d = 3 then (-12 : ℤ) else if d = 2 then 4 else if d = 1 then 6 else 0) =
      6 * (d : ℤ) - 4 * ((d : ℤ) * ((d - 1 : ℕ) : ℤ)) -
        (d : ℤ) * ((d - 1 : ℕ) : ℤ) * ((d - 2 : ℕ) : ℤ) := by
  interval_cases d <;> norm_num

private lemma adj_side_slack (e1 e2 ez : Bool) (hno : ¬ (e1 = true ∧ e2 = true)) :
    let d1 : ℕ := 1 + (if e1 then 1 else 0)
    let d2 : ℕ := 1 + (if e2 then 1 else 0)
    let dz : ℕ := (if e1 then 1 else 0) + (if e2 then 1 else 0) + (if ez then 1 else 0)
    let g : ℕ → ℤ := fun d => if d = 3 then -12 else if d = 2 then 4 else if d = 1 then 6 else 0
    12 ≤ g d1 + g d2 + g dz := by
  cases e1 <;> cases e2 <;> cases ez <;> simp_all

private lemma q3_bool_star3_le_two
    (i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 : Bool)
    (hij0 : ¬ (i00 = true ∧ i10 = true ∧ j00 = true ∧ j10 = true))
    (hij1 : ¬ (i01 = true ∧ i11 = true ∧ j01 = true ∧ j11 = true))
    (hik0 : ¬ (i00 = true ∧ i01 = true ∧ k00 = true ∧ k10 = true))
    (hik1 : ¬ (i10 = true ∧ i11 = true ∧ k01 = true ∧ k11 = true))
    (hjk0 : ¬ (j00 = true ∧ j01 = true ∧ k00 = true ∧ k01 = true))
    (hjk1 : ¬ (j10 = true ∧ j11 = true ∧ k10 = true ∧ k11 = true)) :
    let s : Bool → Bool → Bool → ℕ := fun x y z => if x = true ∧ y = true ∧ z = true then 1 else 0
    s i00 j00 k00 + s i01 j01 k00 + s i10 j00 k01 + s i11 j01 k01 +
    s i00 j10 k10 + s i01 j11 k10 + s i10 j10 k11 + s i11 j11 k11 ≤ 2 := by
  intro s
  have heven : s i00 j00 k00 + s i11 j01 k01 + s i01 j11 k10 + s i10 j10 k11 ≤ 1 := by
    by_cases h1 : i00 = true ∧ j00 = true ∧ k00 = true
    · have h2 : ¬ (i11 = true ∧ j01 = true ∧ k01 = true) := fun h => hjk0 ⟨h1.2.1, h.2.1, h1.2.2, h.2.2⟩
      have h3 : ¬ (i01 = true ∧ j11 = true ∧ k10 = true) := fun h => hik0 ⟨h1.1, h.1, h1.2.2, h.2.2⟩
      have h4 : ¬ (i10 = true ∧ j10 = true ∧ k11 = true) := fun h => hij0 ⟨h1.1, h.1, h1.2.1, h.2.1⟩
      simp [s, h1, h2, h3, h4]
    · by_cases h2 : i11 = true ∧ j01 = true ∧ k01 = true
      · have h3 : ¬ (i01 = true ∧ j11 = true ∧ k10 = true) := fun h => hij1 ⟨h.1, h2.1, h2.2.1, h.2.1⟩
        have h4 : ¬ (i10 = true ∧ j10 = true ∧ k11 = true) := fun h => hik1 ⟨h.1, h2.1, h2.2.2, h.2.2⟩
        simp [s, h1, h2, h3, h4]
      · by_cases h3 : i01 = true ∧ j11 = true ∧ k10 = true
        · have h4 : ¬ (i10 = true ∧ j10 = true ∧ k11 = true) := fun h => hjk1 ⟨h.2.1, h3.2.1, h3.2.2, h.2.2⟩
          simp [s, h1, h2, h3, h4]
        · by_cases h4 : i10 = true ∧ j10 = true ∧ k11 = true <;> simp [s, h1, h2, h3, h4]
  have hodd : s i01 j01 k00 + s i10 j00 k01 + s i00 j10 k10 + s i11 j11 k11 ≤ 1 := by
    by_cases h1 : i01 = true ∧ j01 = true ∧ k00 = true
    · have h2 : ¬ (i10 = true ∧ j00 = true ∧ k01 = true) := fun h => hjk0 ⟨h.2.1, h1.2.1, h1.2.2, h.2.2⟩
      have h3 : ¬ (i00 = true ∧ j10 = true ∧ k10 = true) := fun h => hik0 ⟨h.1, h1.1, h1.2.2, h.2.2⟩
      have h4 : ¬ (i11 = true ∧ j11 = true ∧ k11 = true) := fun h => hij1 ⟨h1.1, h.1, h1.2.1, h.2.1⟩
      simp [s, h1, h2, h3, h4]
    · by_cases h2 : i10 = true ∧ j00 = true ∧ k01 = true
      · have h3 : ¬ (i00 = true ∧ j10 = true ∧ k10 = true) := fun h => hij0 ⟨h.1, h2.1, h2.2.1, h.2.1⟩
        have h4 : ¬ (i11 = true ∧ j11 = true ∧ k11 = true) := fun h => hik1 ⟨h2.1, h.1, h2.2.2, h.2.2⟩
        simp [s, h1, h2, h3, h4]
      · by_cases h3 : i00 = true ∧ j10 = true ∧ k10 = true
        · have h4 : ¬ (i11 = true ∧ j11 = true ∧ k11 = true) := fun h => hjk1 ⟨h3.2.1, h.2.1, h3.2.2, h.2.2⟩
          simp [s, h1, h2, h3, h4]
        · by_cases h4 : i11 = true ∧ j11 = true ∧ k11 = true <;> simp [s, h1, h2, h3, h4]
  omega

private lemma q3_bool_mixed_of_000
    (g : ℕ → ℤ) (hg : ∀ d, g d = if d = 3 then -12 else if d = 2 then 4 else if d = 1 then 6 else 0)
    (i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 : Bool)
    (hij0 : ¬ (i00 = true ∧ i10 = true ∧ j00 = true ∧ j10 = true))
    (hij1 : ¬ (i01 = true ∧ i11 = true ∧ j01 = true ∧ j11 = true))
    (hik0 : ¬ (i00 = true ∧ i01 = true ∧ k00 = true ∧ k10 = true))
    (hik1 : ¬ (i10 = true ∧ i11 = true ∧ k01 = true ∧ k11 = true))
    (hjk0 : ¬ (j00 = true ∧ j01 = true ∧ k00 = true ∧ k01 = true))
    (hjk1 : ¬ (j10 = true ∧ j11 = true ∧ k10 = true ∧ k11 = true))
    (hi00 : i00 = true) (hj00 : j00 = true) (hk00 : k00 = true) :
    let b : Bool → ℕ := fun x => if x then 1 else 0
    0 ≤ g (b i00 + b j00 + b k00) + g (b i01 + b j01 + b k00) +
        g (b i10 + b j00 + b k01) + g (b i11 + b j01 + b k01) +
        g (b i00 + b j10 + b k10) + g (b i01 + b j11 + b k10) +
        g (b i10 + b j10 + b k11) + g (b i11 + b j11 + b k11) := by
  intro b
  subst hi00 hj00 hk00
  have hg_nonneg : ∀ d, d ≤ 2 → 0 ≤ g d := fun d h => by rw [hg]; interval_cases d <;> decide
  have hg_ge4 : ∀ d, 1 ≤ d → d ≤ 2 → 4 ≤ g d := fun d h1 h2 => by rw [hg]; interval_cases d <;> decide
  have hb : ∀ x : Bool, b x ≤ 1 := fun x => by cases x <;> decide
  have eq3 : ∀ x y z : Bool, b x + b y + b z = 3 ↔ (x = true ∧ y = true ∧ z = true) := by
    intro x y z; cases x <;> cases y <;> cases z <;> simp [b]
  have h011 : b i11 + b j01 + b k01 ≤ 2 := by
    have : b i11 + b j01 + b k01 ≠ 3 := by
      intro h; rw [eq3] at h; exact hjk0 ⟨rfl, h.2.1, rfl, h.2.2⟩
    have := hb i11; have := hb j01; have := hb k01; omega
  have h101 : b i01 + b j11 + b k10 ≤ 2 := by
    have : b i01 + b j11 + b k10 ≠ 3 := by
      intro h; rw [eq3] at h; exact hik0 ⟨rfl, h.1, rfl, h.2.2⟩
    have := hb i01; have := hb j11; have := hb k10; omega
  have h110 : b i10 + b j10 + b k11 ≤ 2 := by
    have : b i10 + b j10 + b k11 ≠ 3 := by
      intro h; rw [eq3] at h; exact hij0 ⟨rfl, h.1, rfl, h.2.1⟩
    have := hb i10; have := hb j10; have := hb k11; omega
  have h000 : g (b true + b true + b true) = -12 := by rw [hg]; decide
  have hbT : b true = 1 := rfl
  rw [h000]
  by_cases h111 : b i11 + b j11 + b k11 = 3
  · obtain ⟨hi11, hj11, hk11⟩ := (eq3 i11 j11 k11).mp h111
    subst hi11 hj11 hk11
    have h001 : b i01 + b j01 + b true ≤ 2 := by
      have : b i01 + b j01 + b true ≠ 3 := by
        intro h; rw [eq3] at h; exact hij1 ⟨h.1, rfl, h.2.1, rfl⟩
      have := hb i01; have := hb j01; omega
    have h010 : b i10 + b true + b k01 ≤ 2 := by
      have : b i10 + b true + b k01 ≠ 3 := by
        intro h; rw [eq3] at h; exact hik1 ⟨h.1, rfl, h.2.2, rfl⟩
      have := hb i10; have := hb k01; omega
    have h100 : b true + b j10 + b k10 ≤ 2 := by
      have : b true + b j10 + b k10 ≠ 3 := by
        intro h; rw [eq3] at h; exact hjk1 ⟨h.2.1, rfl, h.2.2, rfl⟩
      have := hb j10; have := hb k10; omega
    have := hg_ge4 (b i01 + b j01 + b true) (by omega) h001
    have := hg_ge4 (b i10 + b true + b k01) (by omega) h010
    have := hg_ge4 (b true + b j10 + b k10) (by omega) h100
    have := hg_ge4 (b true + b j01 + b k01) (by omega) h011
    have := hg_ge4 (b i01 + b true + b k10) (by omega) h101
    have := hg_ge4 (b i10 + b j10 + b true) (by omega) h110
    rw [h000]; linarith
  · by_cases h100 : b true + b j10 + b k10 = 3
    · obtain ⟨_, hj10, hk10⟩ := (eq3 true j10 k10).mp h100
      subst hj10 hk10
      have hi10 : i10 = false := by cases h : i10 <;> simp_all
      have hi01 : i01 = false := by cases h : i01 <;> simp_all
      subst hi10 hi01
      have hs1 := adj_side_slack k01 j01 i11 (by intro ⟨h1, h2⟩; exact hjk0 ⟨rfl, h2, rfl, h1⟩)
      have hs2 := adj_side_slack k11 j11 i11 (by intro ⟨h1, h2⟩; exact hjk1 ⟨rfl, h2, rfl, h1⟩)
      have e1 : b false + b j01 + b true = 1 + b j01 := by simp [b]; ring
      have e2 : b false + b true + b k01 = 1 + b k01 := by simp [b]
      have e3 : b i11 + b j01 + b k01 = b k01 + b j01 + b i11 := by omega
      have e4 : b false + b j11 + b true = 1 + b j11 := by simp [b]; ring
      have e5 : b false + b true + b k11 = 1 + b k11 := by simp [b]
      have e6 : b i11 + b j11 + b k11 = b k11 + b j11 + b i11 := by omega
      rw [h000, e1, e2, e3, e4, e5, e6]
      simp only [hg] at *; dsimp only [b] at hs1 hs2 ⊢; linarith
    · by_cases h010 : b i10 + b true + b k01 = 3
      · obtain ⟨hi10, _, hk01⟩ := (eq3 i10 true k01).mp h010
        subst hi10 hk01
        have hj10 : j10 = false := by cases h : j10 <;> simp_all
        have hj01 : j01 = false := by cases h : j01 <;> simp_all
        subst hj10 hj01
        have hs1 := adj_side_slack k10 i01 j11 (by intro ⟨h1, h2⟩; exact hik0 ⟨rfl, h2, rfl, h1⟩)
        have hs2 := adj_side_slack k11 i11 j11 (by intro ⟨h1, h2⟩; exact hik1 ⟨rfl, h2, rfl, h1⟩)
        have e1 : b i01 + b false + b true = 1 + b i01 := by simp [b]; ring
        have e2 : b true + b false + b k10 = 1 + b k10 := by simp [b]
        have e3 : b i01 + b j11 + b k10 = b k10 + b i01 + b j11 := by omega
        have e4 : b i11 + b false + b true = 1 + b i11 := by simp [b]; ring
        have e5 : b true + b false + b k11 = 1 + b k11 := by simp [b]
        have e6 : b i11 + b j11 + b k11 = b k11 + b i11 + b j11 := by omega
        rw [h000, e1, e2, e3, e4, e5, e6]
        simp only [hg] at *; dsimp only [b] at hs1 hs2 ⊢; linarith
      · by_cases h001 : b i01 + b j01 + b true = 3
        · obtain ⟨hi01, hj01, _⟩ := (eq3 i01 j01 true).mp h001
          subst hi01 hj01
          have hk10 : k10 = false := by cases h : k10 <;> simp_all
          have hk01 : k01 = false := by cases h : k01 <;> simp_all
          subst hk10 hk01
          have hs1 := adj_side_slack j10 i10 k11 (by intro ⟨h1, h2⟩; exact hij0 ⟨rfl, h2, rfl, h1⟩)
          have hs2 := adj_side_slack j11 i11 k11 (by intro ⟨h1, h2⟩; exact hij1 ⟨rfl, h2, rfl, h1⟩)
          have e1 : b i10 + b true + b false = 1 + b i10 := by simp [b]; ring
          have e2 : b true + b j10 + b false = 1 + b j10 := by simp [b]
          have e3 : b i10 + b j10 + b k11 = b j10 + b i10 + b k11 := by omega
          have e4 : b i11 + b true + b false = 1 + b i11 := by simp [b]; ring
          have e5 : b true + b j11 + b false = 1 + b j11 := by simp [b]
          have e6 : b i11 + b j11 + b k11 = b j11 + b i11 + b k11 := by omega
          rw [h000, e1, e2, e3, e4, e5, e6]
          simp only [hg] at *; dsimp only [b] at hs1 hs2 ⊢; linarith
        · have := hb i01; have := hb j01; have := hb i10; have := hb k01
          have := hb j10; have := hb k10; have := hb i11; have := hb j11; have := hb k11
          have := hg_ge4 (b i01 + b j01 + b true) (by omega) (by omega)
          have := hg_ge4 (b i10 + b true + b k01) (by omega) (by omega)
          have := hg_ge4 (b true + b j10 + b k10) (by omega) (by omega)
          have := hg_nonneg (b i11 + b j01 + b k01) h011
          have := hg_nonneg (b i01 + b j11 + b k10) h101
          have := hg_nonneg (b i10 + b j10 + b k11) h110
          have := hg_nonneg (b i11 + b j11 + b k11) (by omega)
          linarith

private lemma q3_bool_mixed_bound
    (i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 : Bool)
    (hij0 : ¬ (i00 = true ∧ i10 = true ∧ j00 = true ∧ j10 = true))
    (hij1 : ¬ (i01 = true ∧ i11 = true ∧ j01 = true ∧ j11 = true))
    (hik0 : ¬ (i00 = true ∧ i01 = true ∧ k00 = true ∧ k10 = true))
    (hik1 : ¬ (i10 = true ∧ i11 = true ∧ k01 = true ∧ k11 = true))
    (hjk0 : ¬ (j00 = true ∧ j01 = true ∧ k00 = true ∧ k01 = true))
    (hjk1 : ¬ (j10 = true ∧ j11 = true ∧ k10 = true ∧ k11 = true)) :
    let b : Bool → ℕ := fun x => if x then 1 else 0
    let d000 := b i00 + b j00 + b k00
    let d001 := b i01 + b j01 + b k00
    let d010 := b i10 + b j00 + b k01
    let d011 := b i11 + b j01 + b k01
    let d100 := b i00 + b j10 + b k10
    let d101 := b i01 + b j11 + b k10
    let d110 := b i10 + b j10 + b k11
    let d111 := b i11 + b j11 + b k11
    let f : ℕ → ℕ := fun d => 4 * (d * (d - 1)) + d * (d - 1) * (d - 2)
    f d000 + f d001 + f d010 + f d011 + f d100 + f d101 + f d110 + f d111 ≤
      6 * (d000 + d001 + d010 + d011 + d100 + d101 + d110 + d111) := by
  intro b d000 d001 d010 d011 d100 d101 d110 d111 f
  let g : ℕ → ℤ := fun d => if d = 3 then -12 else if d = 2 then 4 else if d = 1 then 6 else 0
  have h3 : ∀ x y z : Bool, b x + b y + b z ≤ 3 := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  have hd : d000 ≤ 3 ∧ d001 ≤ 3 ∧ d010 ≤ 3 ∧ d011 ≤ 3 ∧
      d100 ≤ 3 ∧ d101 ≤ 3 ∧ d110 ≤ 3 ∧ d111 ≤ 3 :=
    ⟨h3 _ _ _, h3 _ _ _, h3 _ _ _, h3 _ _ _, h3 _ _ _, h3 _ _ _, h3 _ _ _, h3 _ _ _⟩
  suffices hsum : 0 ≤ g d000 + g d001 + g d010 + g d011 + g d100 + g d101 + g d110 + g d111 by
    have h000 := g_val d000 hd.1
    have h001 := g_val d001 hd.2.1
    have h010 := g_val d010 hd.2.2.1
    have h011 := g_val d011 hd.2.2.2.1
    have h100 := g_val d100 hd.2.2.2.2.1
    have h101 := g_val d101 hd.2.2.2.2.2.1
    have h110 := g_val d110 hd.2.2.2.2.2.2.1
    have h111 := g_val d111 hd.2.2.2.2.2.2.2
    have hZ : (f d000 + f d001 + f d010 + f d011 + f d100 + f d101 + f d110 + f d111 : ℤ) ≤
        6 * (d000 + d001 + d010 + d011 + d100 + d101 + d110 + d111 : ℤ) := by
      dsimp only [f, g] at hsum h000 h001 h010 h011 h100 h101 h110 h111 ⊢
      push_cast; linarith
    exact_mod_cast hZ
  have hg_nonneg : ∀ d, d ≤ 2 → 0 ≤ g d := fun d h => by interval_cases d <;> decide
  have eq3 : ∀ x y z : Bool, b x + b y + b z = 3 ↔ (x = true ∧ y = true ∧ z = true) := by
    intro x y z; cases x <;> cases y <;> cases z <;> simp [b]
  have hg : ∀ d, g d = if d = 3 then -12 else if d = 2 then 4 else if d = 1 then 6 else 0 := fun _ => rfl
  by_cases h000 : d000 = 3
  · obtain ⟨h1, h2, h3⟩ := (eq3 _ _ _).mp h000
    exact q3_bool_mixed_of_000 g hg i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11
      hij0 hij1 hik0 hik1 hjk0 hjk1 h1 h2 h3
  · by_cases h001 : d001 = 3
    · obtain ⟨h1, h2, h3⟩ := (eq3 _ _ _).mp h001
      have h : 0 ≤ g d001 + g d000 + g d011 + g d010 + g d101 + g d100 + g d111 + g d110 :=
        q3_bool_mixed_of_000 g hg i01 i00 i11 i10 j01 j00 j11 j10 k00 k01 k10 k11
          hij1 hij0 (fun ⟨a, b, c, d⟩ => hik0 ⟨b, a, c, d⟩) (fun ⟨a, b, c, d⟩ => hik1 ⟨b, a, c, d⟩)
          (fun ⟨a, b, c, d⟩ => hjk0 ⟨b, a, c, d⟩) (fun ⟨a, b, c, d⟩ => hjk1 ⟨b, a, c, d⟩) h1 h2 h3
      linarith only [h]
    · by_cases h010 : d010 = 3
      · obtain ⟨h1, h2, h3⟩ := (eq3 _ _ _).mp h010
        have h : 0 ≤ g d010 + g d011 + g d000 + g d001 + g d110 + g d111 + g d100 + g d101 :=
          q3_bool_mixed_of_000 g hg i10 i11 i00 i01 j00 j01 j10 j11 k01 k00 k11 k10
            (fun ⟨a, b, c, d⟩ => hij0 ⟨b, a, c, d⟩) (fun ⟨a, b, c, d⟩ => hij1 ⟨b, a, c, d⟩)
            hik1 hik0 (fun ⟨a, b, c, d⟩ => hjk0 ⟨a, b, d, c⟩) (fun ⟨a, b, c, d⟩ => hjk1 ⟨a, b, d, c⟩) h1 h2 h3
        linarith only [h]
      · by_cases h011 : d011 = 3
        · obtain ⟨h1, h2, h3⟩ := (eq3 _ _ _).mp h011
          have h : 0 ≤ g d011 + g d010 + g d001 + g d000 + g d111 + g d110 + g d101 + g d100 :=
            q3_bool_mixed_of_000 g hg i11 i10 i01 i00 j01 j00 j11 j10 k01 k00 k11 k10
              (fun ⟨a, b, c, d⟩ => hij1 ⟨b, a, c, d⟩) (fun ⟨a, b, c, d⟩ => hij0 ⟨b, a, c, d⟩)
              (fun ⟨a, b, c, d⟩ => hik1 ⟨b, a, c, d⟩) (fun ⟨a, b, c, d⟩ => hik0 ⟨b, a, c, d⟩)
              (fun ⟨a, b, c, d⟩ => hjk0 ⟨b, a, d, c⟩) (fun ⟨a, b, c, d⟩ => hjk1 ⟨b, a, d, c⟩) h1 h2 h3
          linarith only [h]
        · by_cases h100 : d100 = 3
          · obtain ⟨h1, h2, h3⟩ := (eq3 _ _ _).mp h100
            have h : 0 ≤ g d100 + g d101 + g d110 + g d111 + g d000 + g d001 + g d010 + g d011 :=
              q3_bool_mixed_of_000 g hg i00 i01 i10 i11 j10 j11 j00 j01 k10 k11 k00 k01
                (fun ⟨a, b, c, d⟩ => hij0 ⟨a, b, d, c⟩) (fun ⟨a, b, c, d⟩ => hij1 ⟨a, b, d, c⟩)
                (fun ⟨a, b, c, d⟩ => hik0 ⟨a, b, d, c⟩) (fun ⟨a, b, c, d⟩ => hik1 ⟨a, b, d, c⟩)
                hjk1 hjk0 h1 h2 h3
            linarith only [h]
          · by_cases h101 : d101 = 3
            · obtain ⟨h1, h2, h3⟩ := (eq3 _ _ _).mp h101
              have h : 0 ≤ g d101 + g d100 + g d111 + g d110 + g d001 + g d000 + g d011 + g d010 :=
                q3_bool_mixed_of_000 g hg i01 i00 i11 i10 j11 j10 j01 j00 k10 k11 k00 k01
                  (fun ⟨a, b, c, d⟩ => hij1 ⟨a, b, d, c⟩) (fun ⟨a, b, c, d⟩ => hij0 ⟨a, b, d, c⟩)
                  (fun ⟨a, b, c, d⟩ => hik0 ⟨b, a, d, c⟩) (fun ⟨a, b, c, d⟩ => hik1 ⟨b, a, d, c⟩)
                  (fun ⟨a, b, c, d⟩ => hjk1 ⟨b, a, c, d⟩) (fun ⟨a, b, c, d⟩ => hjk0 ⟨b, a, c, d⟩) h1 h2 h3
              linarith only [h]
            · by_cases h110 : d110 = 3
              · obtain ⟨h1, h2, h3⟩ := (eq3 _ _ _).mp h110
                have h : 0 ≤ g d110 + g d111 + g d100 + g d101 + g d010 + g d011 + g d000 + g d001 :=
                  q3_bool_mixed_of_000 g hg i10 i11 i00 i01 j10 j11 j00 j01 k11 k10 k01 k00
                    (fun ⟨a, b, c, d⟩ => hij0 ⟨b, a, d, c⟩) (fun ⟨a, b, c, d⟩ => hij1 ⟨b, a, d, c⟩)
                    (fun ⟨a, b, c, d⟩ => hik1 ⟨a, b, d, c⟩) (fun ⟨a, b, c, d⟩ => hik0 ⟨a, b, d, c⟩)
                    (fun ⟨a, b, c, d⟩ => hjk1 ⟨a, b, d, c⟩) (fun ⟨a, b, c, d⟩ => hjk0 ⟨a, b, d, c⟩) h1 h2 h3
                linarith only [h]
              · by_cases h111 : d111 = 3
                · obtain ⟨h1, h2, h3⟩ := (eq3 _ _ _).mp h111
                  have h : 0 ≤ g d111 + g d110 + g d101 + g d100 + g d011 + g d010 + g d001 + g d000 :=
                    q3_bool_mixed_of_000 g hg i11 i10 i01 i00 j11 j10 j01 j00 k11 k10 k01 k00
                      (fun ⟨a, b, c, d⟩ => hij1 ⟨b, a, d, c⟩) (fun ⟨a, b, c, d⟩ => hij0 ⟨b, a, d, c⟩)
                      (fun ⟨a, b, c, d⟩ => hik1 ⟨b, a, d, c⟩) (fun ⟨a, b, c, d⟩ => hik0 ⟨b, a, d, c⟩)
                      (fun ⟨a, b, c, d⟩ => hjk1 ⟨b, a, d, c⟩) (fun ⟨a, b, c, d⟩ => hjk0 ⟨b, a, d, c⟩) h1 h2 h3
                  linarith only [h]
                · have h0 := hg_nonneg d000 (by omega); have h1 := hg_nonneg d001 (by omega)
                  have h2 := hg_nonneg d010 (by omega); have h3 := hg_nonneg d011 (by omega)
                  have h4 := hg_nonneg d100 (by omega); have h5 := hg_nonneg d101 (by omega)
                  have h6 := hg_nonneg d110 (by omega); have h7 := hg_nonneg d111 (by omega)
                  linarith only [h0, h1, h2, h3, h4, h5, h6, h7]

/- ### Part 3: Double-counting both Q_3 bounds over Q_n -/

private lemma local_f_expand (a b c : Bool) :
    let d := (if a then (1 : ℕ) else 0) + (if b then 1 else 0) + (if c then 1 else 0)
    4 * (d * (d - 1)) + d * (d - 1) * (d - 2) =
      8 * ((if a ∧ b then 1 else 0) + (if b ∧ c then 1 else 0) + (if a ∧ c then 1 else 0)) +
        6 * (if a ∧ b ∧ c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma q3_dir_bounds {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (4 * (∑ v : Fin n → Bool,
      if H.Adj v (Function.update v i (!v i)) ∧
         H.Adj v (Function.update v j (!v j)) ∧
         H.Adj v (Function.update v k (!v k)) then (1 : ℕ) else 0) ≤ 2 ^ n) ∧
    (8 * (∑ v : Fin n → Bool,
      ((if H.Adj v (Function.update v i (!v i)) ∧ H.Adj v (Function.update v j (!v j)) then (1 : ℕ) else 0) +
       (if H.Adj v (Function.update v j (!v j)) ∧ H.Adj v (Function.update v k (!v k)) then 1 else 0) +
       (if H.Adj v (Function.update v i (!v i)) ∧ H.Adj v (Function.update v k (!v k)) then 1 else 0))) +
    6 * (∑ v : Fin n → Bool,
      if H.Adj v (Function.update v i (!v i)) ∧
         H.Adj v (Function.update v j (!v j)) ∧
         H.Adj v (Function.update v k (!v k)) then (1 : ℕ) else 0) ≤
    6 * (∑ v : Fin n → Bool,
      ((if H.Adj v (Function.update v i (!v i)) then (1 : ℕ) else 0) +
       (if H.Adj v (Function.update v j (!v j)) then 1 else 0) +
       (if H.Adj v (Function.update v k (!v k)) then 1 else 0)))) := by
  let flip : (Fin n → Bool) → Fin n → (Fin n → Bool) := fun v r => Function.update v r (!v r)
  let act : Bool → Bool → Bool → (Fin n → Bool) → (Fin n → Bool) := fun a b c v =>
    let v1 := if a then flip v i else v
    let v2 := if b then flip v1 j else v1
    if c then flip v2 k else v2
  let d3 : (Fin n → Bool) → ℕ := fun u =>
    (if H.Adj u (flip u i) then 1 else 0) +
    (if H.Adj u (flip u j) then 1 else 0) +
    (if H.Adj u (flip u k) then 1 else 0)
  let F : (Fin n → Bool) → ℕ := fun u =>
    4 * (d3 u * (d3 u - 1)) + d3 u * (d3 u - 1) * (d3 u - 2)
  let S3 : (Fin n → Bool) → ℕ := fun u =>
    if H.Adj u (flip u i) ∧ H.Adj u (flip u j) ∧ H.Adj u (flip u k) then 1 else 0
  have hsum_act : ∀ (g : (Fin n → Bool) → ℕ) (a b c : Bool),
      (∑ v : Fin n → Bool, g (act a b c v)) = ∑ v : Fin n → Bool, g v := by
    intro g a b c
    dsimp only [act]
    have h1 : ∀ f : (Fin n → Bool) → ℕ, (∑ v, f (if c then flip v k else v)) = ∑ v, f v := fun f => by
      cases c
      · rfl
      · exact sum_flip k f
    have h2 : ∀ f : (Fin n → Bool) → ℕ, (∑ v, f (if b then flip v j else v)) = ∑ v, f v := fun f => by
      cases b
      · rfl
      · exact sum_flip j f
    have h3 : ∀ f : (Fin n → Bool) → ℕ, (∑ v, f (if a then flip v i else v)) = ∑ v, f v := fun f => by
      cases a
      · rfl
      · exact sum_flip i f
    rw [h3 (fun v1 => (fun v2 => g (if c then flip v2 k else v2)) (if b then flip v1 j else v1))]
    rw [h2 (fun v2 => g (if c then flip v2 k else v2))]
    exact h1 g
  have horbit : ∀ v : Fin n → Bool,
      (S3 (act false false false v) + S3 (act false false true v) +
       S3 (act false true false v) + S3 (act false true true v) +
       S3 (act true false false v) + S3 (act true false true v) +
       S3 (act true true false v) + S3 (act true true true v) ≤ 2) ∧
      (F (act false false false v) + F (act false false true v) +
       F (act false true false v) + F (act false true true v) +
       F (act true false false v) + F (act true false true v) +
       F (act true true false v) + F (act true true true v) ≤
       6 * (d3 (act false false false v) + d3 (act false false true v) +
            d3 (act false true false v) + d3 (act false true true v) +
            d3 (act true false false v) + d3 (act true false true v) +
            d3 (act true true false v) + d3 (act true true true v))) := by
    intro v
    have hact_i : ∀ b c : Bool, act true b c v = flip (act false b c v) i := by
      intro b c
      cases b <;> cases c
      · rfl
      · exact flip_comm v hik
      · exact flip_comm v hij
      · dsimp only [act, flip]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [flip_comm v hij, flip_comm (Function.update v j (!v j)) hik]
    have hact_j : ∀ a c : Bool, act a true c v = flip (act a false c v) j := by
      intro a c
      cases a <;> cases c
      · rfl
      · exact flip_comm v hjk
      · rfl
      · exact flip_comm (flip v i) hjk
    have hact_k : ∀ a b : Bool, act a b true v = flip (act a b false v) k := by
      intro a b; cases a <;> cases b <;> rfl
    have hadj_sym : ∀ u r, H.Adj (flip u r) (flip (flip u r) r) ↔ H.Adj u (flip u r) := by
      intro u r
      dsimp only [flip]
      rw [flip_invol u r]
      exact SimpleGraph.adj_comm H (Function.update u r (!u r)) u
    let ei : Bool → Bool → Bool := fun b c => decide (H.Adj (act false b c v) (flip (act false b c v) i))
    let ej : Bool → Bool → Bool := fun a c => decide (H.Adj (act a false c v) (flip (act a false c v) j))
    let ek : Bool → Bool → Bool := fun a b => decide (H.Adj (act a b false v) (flip (act a b false v) k))
    have hc4_ij : ∀ c : Bool, ¬ (ei false c = true ∧ ei true c = true ∧ ej false c = true ∧ ej true c = true) := by
      intro c ⟨h1, h2, h3, h4⟩
      simp only [ei, ej, decide_eq_true_eq] at h1 h2 h3 h4
      have h2' : H.Adj (flip (act false false c v) j) (flip (flip (act false false c v) j) i) := by
        simpa only [hact_j false c] using h2
      have h4' : H.Adj (flip (act false false c v) i) (flip (flip (act false false c v) i) j) := by
        simpa only [hact_i false c] using h4
      dsimp only [flip] at h1 h2' h3 h4'
      rw [← flip_comm (act false false c v) hij] at h2'
      exact no_square_of_c4_free H hfree (act false false c v) hij ⟨h1, h4', h2'.symm, h3.symm⟩
    have hc4_ik : ∀ b : Bool, ¬ (ei b false = true ∧ ei b true = true ∧ ek false b = true ∧ ek true b = true) := by
      intro b ⟨h1, h2, h3, h4⟩
      simp only [ei, ek, decide_eq_true_eq] at h1 h2 h3 h4
      have h2' : H.Adj (flip (act false b false v) k) (flip (flip (act false b false v) k) i) := by
        simpa only [hact_k false b] using h2
      have h4' : H.Adj (flip (act false b false v) i) (flip (flip (act false b false v) i) k) := by
        simpa only [hact_i b false] using h4
      dsimp only [flip] at h1 h2' h3 h4'
      rw [← flip_comm (act false b false v) hik] at h2'
      exact no_square_of_c4_free H hfree (act false b false v) hik ⟨h1, h4', h2'.symm, h3.symm⟩
    have hc4_jk : ∀ a : Bool, ¬ (ej a false = true ∧ ej a true = true ∧ ek a false = true ∧ ek a true = true) := by
      intro a ⟨h1, h2, h3, h4⟩
      simp only [ej, ek, decide_eq_true_eq] at h1 h2 h3 h4
      have h2' : H.Adj (flip (act a false false v) k) (flip (flip (act a false false v) k) j) := by
        simpa only [hact_k a false] using h2
      have h4' : H.Adj (flip (act a false false v) j) (flip (flip (act a false false v) j) k) := by
        simpa only [hact_j a false] using h4
      dsimp only [flip] at h1 h2' h3 h4'
      rw [← flip_comm (act a false false v) hjk] at h2'
      exact no_square_of_c4_free H hfree (act a false false v) hjk ⟨h1, h4', h2'.symm, h3.symm⟩
    have hi : ∀ a b c : Bool,
        H.Adj (act a b c v) (flip (act a b c v) i) ↔ H.Adj (act false b c v) (flip (act false b c v) i) := by
      intro a b c; cases a
      · rfl
      · rw [hact_i b c]; exact hadj_sym (act false b c v) i
    have hj : ∀ a b c : Bool,
        H.Adj (act a b c v) (flip (act a b c v) j) ↔ H.Adj (act a false c v) (flip (act a false c v) j) := by
      intro a b c; cases b
      · rfl
      · rw [hact_j a c]; exact hadj_sym (act a false c v) j
    have hk : ∀ a b c : Bool,
        H.Adj (act a b c v) (flip (act a b c v) k) ↔ H.Adj (act a b false v) (flip (act a b false v) k) := by
      intro a b c; cases c
      · rfl
      · rw [hact_k a b]; exact hadj_sym (act a b false v) k
    have hst_eq : ∀ a b c : Bool,
        S3 (act a b c v) = if ei b c = true ∧ ej a c = true ∧ ek a b = true then 1 else 0 := by
      intro a b c
      dsimp only [S3, ei, ej, ek]
      simp only [hi a b c, hj a b c, hk a b c, decide_eq_true_eq]
    have hd_eq : ∀ a b c : Bool,
        d3 (act a b c v) =
          (if ei b c then 1 else 0) + (if ej a c then 1 else 0) + (if ek a b then 1 else 0) := by
      intro a b c
      dsimp only [d3, ei, ej, ek]
      simp only [hi a b c, hj a b c, hk a b c, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · simpa only [hst_eq] using q3_bool_star3_le_two
        (ei false false) (ei false true) (ei true false) (ei true true)
        (ej false false) (ej false true) (ej true false) (ej true true)
        (ek false false) (ek false true) (ek true false) (ek true true)
        (hc4_ij false) (hc4_ij true) (hc4_ik false) (hc4_ik true) (hc4_jk false) (hc4_jk true)
    · simpa only [F, hd_eq] using q3_bool_mixed_bound
        (ei false false) (ei false true) (ei true false) (ei true true)
        (ej false false) (ej false true) (ej true false) (ej true true)
        (ek false false) (ek false true) (ek true false) (ek true true)
        (hc4_ij false) (hc4_ij true) (hc4_ik false) (hc4_ik true) (hc4_jk false) (hc4_jk true)
  refine ⟨?_, ?_⟩
  · have h8 : 8 * (∑ v : Fin n → Bool, S3 v) ≤ 2 * 2 ^ n := by
      have hL : 8 * (∑ v : Fin n → Bool, S3 v) =
          ∑ v : Fin n → Bool,
            (S3 (act false false false v) + S3 (act false false true v) +
             S3 (act false true false v) + S3 (act false true true v) +
             S3 (act true false false v) + S3 (act true false true v) +
             S3 (act true true false v) + S3 (act true true true v)) := by
        simp only [Finset.sum_add_distrib, hsum_act S3]; ring
      rw [hL]
      calc _ ≤ ∑ _v : Fin n → Bool, (2 : ℕ) := Finset.sum_le_sum fun v _ => (horbit v).1
        _ = 2 * 2 ^ n := by simp [Fintype.card_pi, Fintype.card_bool, mul_comm]
    dsimp only [S3, flip] at h8; omega
  · have hsum_ineq : 8 * (∑ v : Fin n → Bool, F v) ≤ 6 * (8 * (∑ v : Fin n → Bool, d3 v)) := by
      have hL : 8 * (∑ v : Fin n → Bool, F v) =
          ∑ v : Fin n → Bool,
            (F (act false false false v) + F (act false false true v) +
             F (act false true false v) + F (act false true true v) +
             F (act true false false v) + F (act true false true v) +
             F (act true true false v) + F (act true true true v)) := by
        simp only [Finset.sum_add_distrib, hsum_act F]; ring
      have hR : 6 * (8 * (∑ v : Fin n → Bool, d3 v)) =
          ∑ v : Fin n → Bool,
            6 * (d3 (act false false false v) + d3 (act false false true v) +
                 d3 (act false true false v) + d3 (act false true true v) +
                 d3 (act true false false v) + d3 (act true false true v) +
                 d3 (act true true false v) + d3 (act true true true v)) := by
        rw [← Finset.mul_sum]; congr 1
        simp only [Finset.sum_add_distrib, hsum_act d3]; ring
      rw [hL, hR]
      exact Finset.sum_le_sum fun v _ => (horbit v).2
    have h8 : (∑ v : Fin n → Bool, F v) ≤ 6 * (∑ v : Fin n → Bool, d3 v) := by omega
    have hF_eq : ∀ v : Fin n → Bool, F v =
        8 * ((if H.Adj v (flip v i) ∧ H.Adj v (flip v j) then (1 : ℕ) else 0) +
             (if H.Adj v (flip v j) ∧ H.Adj v (flip v k) then 1 else 0) +
             (if H.Adj v (flip v i) ∧ H.Adj v (flip v k) then 1 else 0)) +
        6 * (if H.Adj v (flip v i) ∧ H.Adj v (flip v j) ∧ H.Adj v (flip v k) then 1 else 0) := by
      intro v
      have h := local_f_expand (decide (H.Adj v (flip v i))) (decide (H.Adj v (flip v j)))
        (decide (H.Adj v (flip v k)))
      simpa only [F, d3, decide_eq_true_eq] using h
    rw [Finset.sum_congr rfl fun v _ => hF_eq v, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum] at h8
    exact h8

lemma q3_degree_bounds {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    (4 * (∑ v : Fin n → Bool, H.degree v * (H.degree v - 1) * (H.degree v - 2)) ≤
      n * (n - 1) * (n - 2) * 2 ^ n) ∧
    (4 * (n - 2) * (∑ v : Fin n → Bool, H.degree v * (H.degree v - 1)) +
      (∑ v : Fin n → Bool, H.degree v * (H.degree v - 1) * (H.degree v - 2)) ≤
      6 * (n - 1) * (n - 2) * H.edgeSet.ncard) := by
  let T : Finset (Fin n × Fin n × Fin n) :=
    (univ ×ˢ (univ ×ˢ univ)).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  let flip : (Fin n → Bool) → Fin n → (Fin n → Bool) := fun v r => Function.update v r (!v r)
  have hTcard : T.card = n * (n - 1) * (n - 2) := by
    simpa [T] using card_distinct_triples (univ : Finset (Fin n))
  have hsum_triple : ∀ (v : Fin n → Bool),
      (∑ t ∈ T, if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) ∧ H.Adj v (flip v t.2.2)
                then (1 : ℕ) else 0) =
        H.degree v * (H.degree v - 1) * (H.degree v - 2) := by
    intro v
    let s : Finset (Fin n) := univ.filter fun i => H.Adj v (flip v i)
    rw [degree_eq_card_flip H hH v]
    change _ = s.card * (s.card - 1) * (s.card - 2)
    rw [← card_distinct_triples s, ← Finset.card_filter]
    congr 1; ext ⟨i, j, k⟩
    simp only [T, s, mem_filter, mem_product, mem_univ, true_and]
    tauto
  refine ⟨?_, ?_⟩
  · calc 4 * (∑ v : Fin n → Bool, H.degree v * (H.degree v - 1) * (H.degree v - 2))
        = 4 * (∑ v : Fin n → Bool, ∑ t ∈ T,
            if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) ∧ H.Adj v (flip v t.2.2)
            then (1 : ℕ) else 0) := by
          congr 1; exact Finset.sum_congr rfl fun v _ => (hsum_triple v).symm
      _ = ∑ t ∈ T, 4 * (∑ v : Fin n → Bool,
            if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) ∧ H.Adj v (flip v t.2.2)
            then (1 : ℕ) else 0) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _t ∈ T, 2 ^ n := Finset.sum_le_sum fun t ht => by
          obtain ⟨hij, hjk, hik⟩ := (mem_filter.mp ht).2
          exact (q3_dir_bounds H hfree hij hjk hik).1
      _ = n * (n - 1) * (n - 2) * 2 ^ n := by
          rw [Finset.sum_const, smul_eq_mul, hTcard]
  · have hsumT :
        8 * (∑ t ∈ T, ∑ v : Fin n → Bool,
          ((if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) then (1 : ℕ) else 0) +
           (if H.Adj v (flip v t.2.1) ∧ H.Adj v (flip v t.2.2) then 1 else 0) +
           (if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.2) then 1 else 0))) +
        6 * (∑ t ∈ T, ∑ v : Fin n → Bool,
          if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) ∧ H.Adj v (flip v t.2.2)
          then (1 : ℕ) else 0) ≤
        6 * (∑ t ∈ T, ∑ v : Fin n → Bool,
          ((if H.Adj v (flip v t.1) then (1 : ℕ) else 0) +
           (if H.Adj v (flip v t.2.1) then 1 else 0) +
           (if H.Adj v (flip v t.2.2) then 1 else 0))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hij, hjk, hik⟩ := (mem_filter.mp ht).2
      exact (q3_dir_bounds H hfree hij hjk hik).2
    have hcard_erase2 : ∀ (i j : Fin n), i ≠ j → ((univ.erase i).erase j).card = n - 2 := by
      intro i j hij
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      omega
    have hsumT_decomp : ∀ (f : Fin n → Fin n → Fin n → ℕ),
        (∑ t ∈ T, f t.1 t.2.1 t.2.2) =
          ∑ i : Fin n, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, f i j k := by
      intro f
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_product]
      have hfilt1 : (univ : Finset (Fin n)).filter (fun j => i ≠ j) = univ.erase i := by
        ext j; simp [Finset.mem_erase, eq_comm]
      have h1 : (∑ j : Fin n, ∑ k : Fin n, if i ≠ j ∧ j ≠ k ∧ i ≠ k then f i j k else 0) =
          ∑ j ∈ univ.erase i, ∑ k : Fin n, if j ≠ k ∧ i ≠ k then f i j k else 0 := by
        rw [← hfilt1, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [h1]
      apply Finset.sum_congr rfl
      intro j _
      have hfilt2 : (univ : Finset (Fin n)).filter (fun k => j ≠ k ∧ i ≠ k) = (univ.erase i).erase j := by
        ext k; simp [Finset.mem_erase, eq_comm]
      rw [← hfilt2, Finset.sum_filter]
    have hsum_single : ∀ (v : Fin n → Bool),
        (∑ t ∈ T, ((if H.Adj v (flip v t.1) then (1 : ℕ) else 0) +
                   (if H.Adj v (flip v t.2.1) then 1 else 0) +
                   (if H.Adj v (flip v t.2.2) then 1 else 0))) =
          3 * (n - 1) * (n - 2) * H.degree v := by
      intro v
      have h1 : (∑ t ∈ T, if H.Adj v (flip v t.1) then (1 : ℕ) else 0) =
          (n - 1) * (n - 2) * H.degree v := by
        rw [hsumT_decomp (fun i _ _ => if H.Adj v (flip v i) then (1 : ℕ) else 0)]
        have hinner : ∀ i : Fin n,
            (∑ j ∈ univ.erase i, ∑ _k ∈ (univ.erase i).erase j,
              if H.Adj v (flip v i) then (1 : ℕ) else 0) =
            (n - 1) * (n - 2) * (if H.Adj v (flip v i) then (1 : ℕ) else 0) := by
          intro i
          have hstep : ∀ j ∈ univ.erase i,
              (∑ _k ∈ (univ.erase i).erase j, if H.Adj v (flip v i) then (1 : ℕ) else 0) =
              (n - 2) * (if H.Adj v (flip v i) then (1 : ℕ) else 0) := by
            intro j hj
            rw [Finset.sum_const, smul_eq_mul, hcard_erase2 i j (Finset.mem_erase.mp hj).1.symm]
          rw [Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul,
              Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, mul_assoc]
        rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum,
            degree_eq_card_flip H hH v, Finset.card_filter]
      have h2 : (∑ t ∈ T, if H.Adj v (flip v t.2.1) then (1 : ℕ) else 0) =
          ∑ t ∈ T, if H.Adj v (flip v t.1) then (1 : ℕ) else 0 := by
        refine Finset.sum_bij (fun t _ => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_ ?_
        · intro ⟨i, j, k⟩ ht
          simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢
          exact ⟨ht.1.symm, ht.2.2, ht.2.1⟩
        · intro ⟨i1, j1, k1⟩ _ ⟨i2, j2, k2⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
        · intro ⟨i, j, k⟩ ht
          refine ⟨(j, i, k), ?_, rfl⟩
          simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢
          exact ⟨ht.1.symm, ht.2.2, ht.2.1⟩
        · intro _ _; rfl
      have h3 : (∑ t ∈ T, if H.Adj v (flip v t.2.2) then (1 : ℕ) else 0) =
          ∑ t ∈ T, if H.Adj v (flip v t.1) then (1 : ℕ) else 0 := by
        refine Finset.sum_bij (fun t _ => (t.2.2, t.2.1, t.1)) ?_ ?_ ?_ ?_
        · intro ⟨i, j, k⟩ ht
          simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢
          exact ⟨ht.2.1.symm, ht.1.symm, ht.2.2.symm⟩
        · intro ⟨i1, j1, k1⟩ _ ⟨i2, j2, k2⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1)
        · intro ⟨i, j, k⟩ ht
          refine ⟨(k, j, i), ?_, rfl⟩
          simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢
          exact ⟨ht.2.1.symm, ht.1.symm, ht.2.2.symm⟩
        · intro _ _; rfl
      simp only [Finset.sum_add_distrib, h2, h3, h1]; ring
    have hsum_pair : ∀ (v : Fin n → Bool),
        (∑ t ∈ T, ((if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) then (1 : ℕ) else 0) +
                   (if H.Adj v (flip v t.2.1) ∧ H.Adj v (flip v t.2.2) then 1 else 0) +
                   (if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.2) then 1 else 0))) =
          3 * (n - 2) * (H.degree v * (H.degree v - 1)) := by
      intro v
      have h1 : (∑ t ∈ T, if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) then (1 : ℕ) else 0) =
          (n - 2) * (H.degree v * (H.degree v - 1)) := by
        rw [hsumT_decomp (fun i j _ => if H.Adj v (flip v i) ∧ H.Adj v (flip v j) then (1 : ℕ) else 0)]
        have hinner : ∀ i : Fin n, ∀ j ∈ univ.erase i,
            (∑ _k ∈ (univ.erase i).erase j, if H.Adj v (flip v i) ∧ H.Adj v (flip v j) then (1 : ℕ) else 0) =
            (n - 2) * (if H.Adj v (flip v i) ∧ H.Adj v (flip v j) then (1 : ℕ) else 0) := by
          intro i j hj
          rw [Finset.sum_const, smul_eq_mul, hcard_erase2 i j (Finset.mem_erase.mp hj).1.symm]
        have houter : (∑ i : Fin n, ∑ j ∈ univ.erase i,
            ∑ _k ∈ (univ.erase i).erase j, if H.Adj v (flip v i) ∧ H.Adj v (flip v j) then (1 : ℕ) else 0) =
            (n - 2) * (∑ i : Fin n, ∑ j ∈ univ.erase i,
              if H.Adj v (flip v i) ∧ H.Adj v (flip v j) then (1 : ℕ) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj => hinner i j hj
        rw [houter]; congr 1
        let s := univ.filter fun i : Fin n => H.Adj v (flip v i)
        rw [degree_eq_card_flip H hH v]
        change _ = s.card * (s.card - 1)
        have hEq : (∑ i : Fin n, ∑ j ∈ univ.erase i,
            if H.Adj v (flip v i) ∧ H.Adj v (flip v j) then (1 : ℕ) else 0) =
            ∑ i ∈ s, (s.erase i).card := by
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => H.Adj v (flip v i))]
          have hzero : (∑ i ∈ univ.filter (fun i => ¬ H.Adj v (flip v i)),
              ∑ j ∈ univ.erase i, if H.Adj v (flip v i) ∧ H.Adj v (flip v j) then (1 : ℕ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hni : ¬ H.Adj v (flip v i) := (mem_filter.mp hi).2
            simp [hni]
          rw [hzero, add_zero]
          apply Finset.sum_congr rfl
          intro i hi
          have hai : H.Adj v (flip v i) := (mem_filter.mp hi).2
          rw [← Finset.card_filter]
          congr 1; ext j
          simp only [s, mem_filter, mem_erase, mem_univ, true_and, hai]
          tauto
        rw [hEq]
        have hterm : ∀ i ∈ s, (s.erase i).card = s.card - 1 := fun i hi => Finset.card_erase_of_mem hi
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have h2 : (∑ t ∈ T, if H.Adj v (flip v t.2.1) ∧ H.Adj v (flip v t.2.2) then (1 : ℕ) else 0) =
          ∑ t ∈ T, if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) then (1 : ℕ) else 0 := by
        refine Finset.sum_bij (fun t _ => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_ ?_
        · intro ⟨i, j, k⟩ ht
          simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢
          exact ⟨ht.2.1, ht.2.2.symm, ht.1.symm⟩
        · intro ⟨i1, j1, k1⟩ _ ⟨i2, j2, k2⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
        · intro ⟨i, j, k⟩ ht
          refine ⟨(k, i, j), ?_, rfl⟩
          simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢
          exact ⟨ht.2.2.symm, ht.1, ht.2.1.symm⟩
        · intro _ _; rfl
      have h3 : (∑ t ∈ T, if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.2) then (1 : ℕ) else 0) =
          ∑ t ∈ T, if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) then (1 : ℕ) else 0 := by
        refine Finset.sum_bij (fun t _ => (t.1, t.2.2, t.2.1)) ?_ ?_ ?_ ?_
        · intro ⟨i, j, k⟩ ht
          simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢
          exact ⟨ht.2.2, ht.2.1.symm, ht.1⟩
        · intro ⟨i1, j1, k1⟩ _ ⟨i2, j2, k2⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
        · intro ⟨i, j, k⟩ ht
          refine ⟨(i, k, j), ?_, rfl⟩
          simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢
          exact ⟨ht.2.2, ht.2.1.symm, ht.1⟩
        · intro _ _; rfl
      simp only [Finset.sum_add_distrib, h2, h3, h1]; ring
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T), Finset.sum_comm (s := T)] at hsumT
    simp_rw [hsum_pair, hsum_triple, hsum_single, ← Finset.mul_sum] at hsumT
    rw [sum_degree_eq_twice_ncard H] at hsumT
    linarith

/- ### Part 4: Moment identities and unconditional threshold eliminations -/

private lemma sum_deg_sq_identity {n : ℕ} (H : SimpleGraph (Fin n → Bool)) :
    let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
    let V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
    (∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - 1)) =
      (2 : ℝ) ^ n * dbar * (dbar - 1) + V := by
  intro dbar V
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_d : (∑ v : Fin n → Bool, (H.degree v : ℝ)) = (2 : ℝ) ^ n * dbar := by
    have hnat : (∑ v : Fin n → Bool, (H.degree v : ℝ)) = 2 * (H.edgeSet.ncard : ℝ) := by
      exact_mod_cast sum_degree_eq_twice_ncard H
    rw [hnat]; dsimp only [dbar]; field_simp [h2pos.ne']
  have hpt : ∀ v : Fin n → Bool,
      (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) =
        ((H.degree v : ℝ) - dbar) ^ 2 + (2 * dbar - 1) * (H.degree v : ℝ) - dbar ^ 2 := fun v => by
    ring
  rw [Finset.sum_congr rfl fun v _ => hpt v]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin]
  rw [hsum_d]; dsimp only [V]; push_cast; ring

private lemma sum_deg_cube_skew_identity {n : ℕ} (H : SimpleGraph (Fin n → Bool)) :
    let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
    let V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
    let S : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 3
    (∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2)) =
      (2 : ℝ) ^ n * dbar * (dbar - 1) * (dbar - 2) + (3 * dbar - 3) * V + S := by
  intro dbar V S
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_d : (∑ v : Fin n → Bool, (H.degree v : ℝ)) = (2 : ℝ) ^ n * dbar := by
    have hnat : (∑ v : Fin n → Bool, (H.degree v : ℝ)) = 2 * (H.edgeSet.ncard : ℝ) := by
      exact_mod_cast sum_degree_eq_twice_ncard H
    rw [hnat]; dsimp only [dbar]; field_simp [h2pos.ne']
  have hpt : ∀ v : Fin n → Bool,
      (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2) =
        ((H.degree v : ℝ) - dbar) ^ 3 + (3 * dbar - 3) * ((H.degree v : ℝ) - dbar) ^ 2 +
        (3 * dbar ^ 2 - 6 * dbar + 2) * (H.degree v : ℝ) -
        (2 * dbar ^ 3 - 3 * dbar ^ 2) := fun v => by
    ring
  rw [Finset.sum_congr rfl fun v _ => hpt v]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin]
  rw [hsum_d]; dsimp only [V, S]; push_cast; ring

private lemma skew_ge_neg_dbar_var {n : ℕ} (H : SimpleGraph (Fin n → Bool)) :
    let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
    let V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
    let S : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 3
    0 ≤ S + dbar * V := by
  intro dbar V S
  have hnonneg : 0 ≤ ∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - dbar) ^ 2 :=
    Finset.sum_nonneg fun v _ => by positivity
  have hEq : (∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - dbar) ^ 2) =
      S + dbar * V := by
    dsimp only [S, V]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _; ring
  linarith

private lemma c4_of_density_ge_62999 {n : ℕ} (hn : 100000 ≤ n) (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n)
    (he : (62999 / 100000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H := by
  by_contra hfree
  have hnat := (q3_degree_bounds H hH hfree).1
  have hcast3 : ∀ v : Fin n → Bool,
      ((H.degree v * (H.degree v - 1) * (H.degree v - 2) : ℕ) : ℝ) =
        (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2) := by
    intro v
    by_cases h0 : H.degree v = 0
    · simp [h0]
    · by_cases h1 : H.degree v = 1
      · simp [h1]
      · have h2 : 2 ≤ H.degree v := by omega
        push_cast [Nat.cast_sub (by omega : 1 ≤ H.degree v), Nat.cast_sub h2]; ring
  have hR : ((4 * (∑ v : Fin n → Bool, H.degree v * (H.degree v - 1) * (H.degree v - 2)) : ℕ) : ℝ) ≤
      ((n * (n - 1) * (n - 2) * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hR
  have hS3 : (∑ v : Fin n → Bool, ((H.degree v : ℝ) * ((H.degree v - 1 : ℕ) : ℝ) * ((H.degree v - 2 : ℕ) : ℝ))) =
      ∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2) :=
    Finset.sum_congr rfl fun v _ => by simpa [Nat.cast_mul] using hcast3 v
  rw [hS3, sum_deg_cube_skew_identity H] at hR
  have hskew := skew_ge_neg_dbar_var H
  set dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
  set V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
  set S : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 3
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnR : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2pow : 2 * (2 : ℝ) ^ (n - 1 : ℕ) = (2 : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hdbar : (62999 / 100000 : ℝ) * (n : ℝ) ≤ dbar := by
    have h2 : (62999 / 100000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n ≤ 2 * (H.edgeSet.ncard : ℝ) := by
      nlinarith only [he, h2pow]
    dsimp only [dbar]
    exact (le_div_iff₀ h2pos).mpr h2
  have hVnonneg : 0 ≤ V := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h2d3 : 0 ≤ 2 * dbar - 3 := by linarith
  have hcub : 4 * (dbar * (dbar - 1) * (dbar - 2)) ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have h1 : 4 * ((2 : ℝ) ^ n * dbar * (dbar - 1) * (dbar - 2)) ≤
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n := by
      nlinarith only [hR, hskew, hVnonneg, h2d3]
    nlinarith only [h1, h2pos]
  set a : ℝ := (62999 / 100000 : ℝ) * (n : ℝ)
  set t : ℝ := dbar - a
  have ht : 0 ≤ t := by linarith
  have hdbar_eq : dbar = a + t := by ring
  rw [hdbar_eq] at hcub
  have h0 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) < 4 * (a * (a - 1) * (a - 2)) := by
    dsimp only [a]
    have hn2 : (100000 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith only [hnR, hn2]
  have hlin : 0 ≤ 3 * a ^ 2 - 6 * a + 2 := by dsimp only [a]; nlinarith only [hnR]
  have hquad : 0 ≤ 3 * a - 3 := by dsimp only [a]; linarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have hre : 4 * ((a + t) * (a + t - 1) * (a + t - 2)) =
      4 * (a * (a - 1) * (a - 2)) + 4 * t * (3 * a ^ 2 - 6 * a + 2) +
      4 * t ^ 2 * (3 * a - 3) + 4 * t ^ 3 := by ring
  nlinarith only [hcub, h0, hlin, hquad, ht, ht2, ht3, hre]

private lemma c4_of_high_var_eps_ge {n : ℕ} (hn : 10000 ≤ n) (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) {ε : ℝ} (hε : 79 / 1000 ≤ ε)
    (he : (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ))
    (hV : (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤
      ∑ v : Fin n → Bool, ((H.degree v : ℝ) - 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n) ^ 2) :
    cycleGraph 4 ⊑ H := by
  by_contra hfree
  have hnat := (q3_degree_bounds H hH hfree).2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
  set V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
  set S : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 3
  have h2e : 2 * (H.edgeSet.ncard : ℝ) = (2 : ℝ) ^ n * dbar := by
    dsimp only [dbar]; field_simp [h2pos.ne']
  have hcast2 : ∀ v : Fin n → Bool,
      ((H.degree v * (H.degree v - 1) : ℕ) : ℝ) = (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) := by
    intro v
    rcases Nat.eq_zero_or_pos (H.degree v) with h0 | hpos
    · simp [h0]
    · push_cast [Nat.cast_sub hpos]; ring
  have hcast3 : ∀ v : Fin n → Bool,
      ((H.degree v * (H.degree v - 1) * (H.degree v - 2) : ℕ) : ℝ) =
        (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2) := by
    intro v
    by_cases h0 : H.degree v = 0
    · simp [h0]
    · by_cases h1 : H.degree v = 1
      · simp [h1]
      · have h2 : 2 ≤ H.degree v := by omega
        push_cast [Nat.cast_sub (by omega : 1 ≤ H.degree v), Nat.cast_sub h2]; ring
  have hR : ((4 * (n - 2) * (∑ v : Fin n → Bool, H.degree v * (H.degree v - 1)) +
      (∑ v : Fin n → Bool, H.degree v * (H.degree v - 1) * (H.degree v - 2)) : ℕ) : ℝ) ≤
      ((6 * (n - 1) * (n - 2) * H.edgeSet.ncard : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hR
  have hS2 : (∑ v : Fin n → Bool, ((H.degree v : ℝ) * ((H.degree v - 1 : ℕ) : ℝ))) =
      ∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) :=
    Finset.sum_congr rfl fun v _ => by simpa [Nat.cast_mul] using hcast2 v
  have hS3 : (∑ v : Fin n → Bool, ((H.degree v : ℝ) * ((H.degree v - 1 : ℕ) : ℝ) * ((H.degree v - 2 : ℕ) : ℝ))) =
      ∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2) :=
    Finset.sum_congr rfl fun v _ => by simpa [Nat.cast_mul] using hcast3 v
  rw [hS2, hS3, sum_deg_sq_identity H, sum_deg_cube_skew_identity H] at hR
  have h2e' : 6 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (H.edgeSet.ncard : ℝ) =
      3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n * dbar := by
    linear_combination 3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * h2e
  have hmix : 4 * ((n : ℝ) - 2) * ((2 : ℝ) ^ n * dbar * (dbar - 1) + V) +
      ((2 : ℝ) ^ n * dbar * (dbar - 1) * (dbar - 2) + (3 * dbar - 3) * V + S) ≤
      3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n * dbar := by
    dsimp only [dbar, V, S] at hR ⊢; linarith
  have hskew := skew_ge_neg_dbar_var H
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2pow : 2 * (2 : ℝ) ^ (n - 1 : ℕ) = (2 : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hdbar : (579 / 1000 : ℝ) * (n : ℝ) ≤ dbar := by
    have h1 : (579 / 1000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) := by
      have hpos : (0 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) := by positivity
      nlinarith only [hε, he, hpos]
    have h2 : (579 / 1000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n ≤ 2 * (H.edgeSet.ncard : ℝ) := by
      nlinarith only [h1, h2pow]
    dsimp only [dbar]
    exact (le_div_iff₀ h2pos).mpr h2
  have hVlo : (79 / 2000 : ℝ) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ V := by
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by positivity
    nlinarith only [hε, hV, hpos]
  have hcomb : 4 * ((n : ℝ) - 2) * ((2 : ℝ) ^ n * dbar * (dbar - 1) + V) +
      ((2 : ℝ) ^ n * dbar * (dbar - 1) * (dbar - 2) + (2 * dbar - 3) * V) ≤
      3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n * dbar := by
    dsimp only [dbar, V, S] at hskew ⊢; linarith
  have hVcoeff : (0 : ℝ) ≤ 4 * ((n : ℝ) - 2) + (2 * dbar - 3) := by nlinarith
  have hstep1 : 4 * ((n : ℝ) - 2) * ((2 : ℝ) ^ n * dbar * (dbar - 1)) +
      (2 : ℝ) ^ n * dbar * (dbar - 1) * (dbar - 2) +
      (4 * ((n : ℝ) - 2) + (2 * dbar - 3)) * ((79 / 2000 : ℝ) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤
      3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n * dbar := by
    nlinarith only [hcomb, hVlo, hVcoeff]
  have hstep2 : 4 * ((n : ℝ) - 2) * (dbar * (dbar - 1)) +
      dbar * (dbar - 1) * (dbar - 2) +
      (4 * ((n : ℝ) - 2) + (2 * dbar - 3)) * ((79 / 2000 : ℝ) * (n : ℝ) ^ 2) ≤
      3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * dbar := by
    nlinarith only [hstep1, h2pos]
  set a : ℝ := (579 / 1000 : ℝ) * (n : ℝ)
  set t : ℝ := dbar - a
  have ht : 0 ≤ t := by linarith
  have hdbar_eq : dbar = a + t := by ring
  rw [hdbar_eq] at hstep2
  have h0 : (0 : ℝ) <
      4 * ((n : ℝ) - 2) * (a * (a - 1)) + a * (a - 1) * (a - 2) +
      (4 * ((n : ℝ) - 2) + (2 * a - 3)) * ((79 / 2000 : ℝ) * (n : ℝ) ^ 2) -
      3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * a := by
    dsimp only [a]
    have hn2 : (10000 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith only [hnR, hn2]
  have hlin : (0 : ℝ) ≤
      3 * a ^ 2 + 8 * a * (n : ℝ) - 22 * a - (2921 / 1000 : ℝ) * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 4 := by
    dsimp only [a]; nlinarith only [hnR]
  have hquad : (0 : ℝ) ≤ 3 * a + 4 * (n : ℝ) - 11 := by
    dsimp only [a]; linarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have hre :
      4 * ((n : ℝ) - 2) * ((a + t) * (a + t - 1)) +
      (a + t) * (a + t - 1) * (a + t - 2) +
      (4 * ((n : ℝ) - 2) + (2 * (a + t) - 3)) * ((79 / 2000 : ℝ) * (n : ℝ) ^ 2) -
      3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (a + t) =
      (4 * ((n : ℝ) - 2) * (a * (a - 1)) + a * (a - 1) * (a - 2) +
        (4 * ((n : ℝ) - 2) + (2 * a - 3)) * ((79 / 2000 : ℝ) * (n : ℝ) ^ 2) -
        3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * a) +
      t * (3 * a ^ 2 + 8 * a * (n : ℝ) - 22 * a - (2921 / 1000 : ℝ) * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 4) +
      t ^ 2 * (3 * a + 4 * (n : ℝ) - 11) + t ^ 3 := by ring
  nlinarith only [hstep2, h0, hlin, hquad, ht, ht2, ht3, hre]

/- ### Reduction hypotheses H1 and H2 -/

/-- Low degree-variance regime (`0 < ε < 13 / 100`, `V < (ε / 2) * n^2 * 2^n`) for a single
maximal `C_4`-free subgraph of `Q_n`, equipped with both proved `Q_3` degree-star bounds. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 13 / 100 → ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n → Bool), G ≤ hypercube n →
      (∀ J : SimpleGraph (Fin n → Bool), G ≤ J → J ≤ hypercube n → ¬ cycleGraph 4 ⊑ J → J = G) →
      let dbar : ℝ := 2 * (G.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
      let V : ℝ := ∑ v : Fin n → Bool, ((G.degree v : ℝ) - dbar) ^ 2
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (G.edgeSet.ncard : ℝ) →
      4 * (∑ v : Fin n → Bool, G.degree v * (G.degree v - 1) * (G.degree v - 2)) ≤
        n * (n - 1) * (n - 2) * 2 ^ n →
      4 * (n - 2) * (∑ v : Fin n → Bool, G.degree v * (G.degree v - 1)) +
        (∑ v : Fin n → Bool, G.degree v * (G.degree v - 1) * (G.degree v - 2)) ≤
        6 * (n - 1) * (n - 2) * G.edgeSet.ncard →
      V < (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n →
      cycleGraph 4 ⊑ G

/-- High degree-variance regime (`0 < ε < 79 / 1000`, `(ε / 2) * n^2 * 2^n ≤ V`) for a single
maximal `C_4`-free subgraph of `Q_n`, equipped with both proved `Q_3` degree-star bounds. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 79 / 1000 → ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n → Bool), G ≤ hypercube n →
      (∀ J : SimpleGraph (Fin n → Bool), G ≤ J → J ≤ hypercube n → ¬ cycleGraph 4 ⊑ J → J = G) →
      let dbar : ℝ := 2 * (G.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
      let V : ℝ := ∑ v : Fin n → Bool, ((G.degree v : ℝ) - dbar) ^ 2
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (G.edgeSet.ncard : ℝ) →
      4 * (∑ v : Fin n → Bool, G.degree v * (G.degree v - 1) * (G.degree v - 2)) ≤
        n * (n - 1) * (n - 2) * 2 ^ n →
      4 * (n - 2) * (∑ v : Fin n → Bool, G.degree v * (G.degree v - 1)) +
        (∑ v : Fin n → Bool, G.degree v * (G.degree v - 1) * (G.degree v - 2)) ≤
        6 * (n - 1) * (n - 2) * G.edgeSet.ncard →
      (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ V →
      cycleGraph 4 ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1.H2 := by
  intro h1 h2 δ hδ
  by_cases hbig : (13 / 100 : ℝ) ≤ δ
  · refine ⟨100000, fun L R hL hR hLfree hRfree _ _ => ?_⟩
    refine ⟨0, Fin.elim0, Fin.elim0, fun ⟨_, i⟩ => i.elim0, fun j => j.elim0, ?_⟩
    have hLlt : (L.edgeSet.ncard : ℝ) < (62999 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 - 1 : ℕ) := by
      by_contra hge
      exact hLfree (c4_of_density_ge_62999 le_rfl L hL (le_of_not_gt hge))
    have hRlt : (R.edgeSet.ncard : ℝ) < (62999 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 - 1 : ℕ) := by
      by_contra hge
      exact hRfree (c4_of_density_ge_62999 le_rfl R hR (le_of_not_gt hge))
    have h2pow : 2 * (2 : ℝ) ^ (100000 - 1 : ℕ) = (2 : ℝ) ^ (100000 : ℕ) := by
      rw [← pow_succ']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (100000 : ℕ) := by positivity
    have hsum : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) <
        (62999 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 : ℕ) := by
      have hadd := add_lt_add hLlt hRlt
      have hrhs : (62999 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 - 1 : ℕ) +
          (62999 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 - 1 : ℕ) =
          (62999 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 : ℕ) := by
        rw [← two_mul, ← mul_assoc, mul_comm 2, mul_assoc, mul_assoc, h2pow, ← mul_assoc]
      exact lt_of_lt_of_eq hadd hrhs
    have hcoef : (62999 / 100000 : ℝ) * (100000 : ℝ) + 1 ≤ (1 / 2 + δ) * ((100000 : ℝ) + 1) := by
      linarith
    have h1 : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) + (2 : ℝ) ^ (100000 : ℕ) ≤
        ((62999 / 100000 : ℝ) * (100000 : ℝ) + 1) * (2 : ℝ) ^ (100000 : ℕ) := by
      rw [add_mul, one_mul]
      gcongr
    have h2 : ((62999 / 100000 : ℝ) * (100000 : ℝ) + 1) * (2 : ℝ) ^ (100000 : ℕ) ≤
        (1 / 2 + δ) * ((100000 : ℝ) + 1) * (2 : ℝ) ^ (100000 : ℕ) :=
      mul_le_mul_of_nonneg_right hcoef h2pos.le
    push_cast
    simpa [add_zero] using le_trans h1 h2
  · push Not at hbig
    set ε : ℝ := (99 / 100 : ℝ) * δ
    have hεpos : 0 < ε := by dsimp only [ε]; linarith
    have hεlt : ε < 13 / 100 := by dsimp only [ε]; linarith
    have hgap : 0 < δ - ε := by dsimp only [ε]; linarith
    obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / (2 * (δ - ε)))
    have hM0_ev : ∀ᶠ m : ℕ in atTop, 1 / 2 ≤ (δ - ε) * (m : ℝ) := by
      filter_upwards [eventually_ge_atTop M0] with m hm
      have hmR : (M0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 / (2 * (δ - ε)) < (m : ℝ) := lt_of_lt_of_le hM0 hmR
      have h2 : 1 < (m : ℝ) * (2 * (δ - ε)) := (div_lt_iff₀ (by positivity)).mp h1
      linarith
    have hcap_ev : ∀ᶠ m : ℕ in atTop,
        ∀ G : SimpleGraph (Fin m → Bool), G ≤ hypercube m → ¬ cycleGraph 4 ⊑ G →
          (∀ J : SimpleGraph (Fin m → Bool), G ≤ J → J ≤ hypercube m → ¬ cycleGraph 4 ⊑ J → J = G) →
          (G.edgeSet.ncard : ℝ) < (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ) := by
      by_cases hε79 : (79 / 1000 : ℝ) ≤ ε
      · filter_upwards [(eventually_ge_atTop 10000).and (h1 ε hεpos hεlt)] with m ⟨hm, hm1⟩
        intro G hG hGfree hGmax
        by_contra hge
        have hle := le_of_not_gt hge
        have ⟨hb1, hb2⟩ := q3_degree_bounds G hG hGfree
        set dbar : ℝ := 2 * (G.edgeSet.ncard : ℝ) / (2 : ℝ) ^ m
        set V : ℝ := ∑ v : Fin m → Bool, ((G.degree v : ℝ) - dbar) ^ 2
        by_cases hlow : V < (ε / 2) * (m : ℝ) ^ 2 * (2 : ℝ) ^ m
        · exact hGfree (hm1 G hG hGmax hle hb1 hb2 hlow)
        · exact hGfree (c4_of_high_var_eps_ge hm G hG hε79 hle (le_of_not_gt hlow))
      · push Not at hε79
        filter_upwards [(h1 ε hεpos hεlt).and (h2 ε hεpos hε79)] with m ⟨hm1, hm2⟩
        intro G hG hGfree hGmax
        by_contra hge
        have hle := le_of_not_gt hge
        have ⟨hb1, hb2⟩ := q3_degree_bounds G hG hGfree
        set dbar : ℝ := 2 * (G.edgeSet.ncard : ℝ) / (2 : ℝ) ^ m
        set V : ℝ := ∑ v : Fin m → Bool, ((G.degree v : ℝ) - dbar) ^ 2
        by_cases hlow : V < (ε / 2) * (m : ℝ) ^ 2 * (2 : ℝ) ^ m
        · exact hGfree (hm1 G hG hGmax hle hb1 hb2 hlow)
        · exact hGfree (hm2 G hG hGmax hle hb1 hb2 (le_of_not_gt hlow))
    obtain ⟨m, hm1, hmM, hmcap⟩ :=
      ((eventually_ge_atTop 1).and (hM0_ev.and hcap_ev)).exists
    refine ⟨m, fun L R hL hR hLfree hRfree hLmax hRmax => ?_⟩
    refine ⟨0, Fin.elim0, Fin.elim0, fun ⟨_, i⟩ => i.elim0, fun j => j.elim0, ?_⟩
    have hLlt := hmcap L hL hLfree hLmax
    have hRlt := hmcap R hR hRfree hRmax
    have h2pow : 2 * (2 : ℝ) ^ (m - 1 : ℕ) = (2 : ℝ) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsum : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) <
        (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ m := by
      have hadd := add_lt_add hLlt hRlt
      have hrhs : (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ) +
          (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ (m - 1 : ℕ) =
          (1 / 2 + ε) * (m : ℝ) * (2 : ℝ) ^ m := by
        rw [← h2pow]; ring
      linarith
    have hcoef : (1 / 2 + ε) * (m : ℝ) + 1 ≤ (1 / 2 + δ) * ((m : ℝ) + 1) := by
      nlinarith only [hmM, hδ]
    have hmul : ((1 / 2 + ε) * (m : ℝ) + 1) * (2 : ℝ) ^ m ≤
        ((1 / 2 + δ) * ((m : ℝ) + 1)) * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hcoef h2pos.le
    push_cast
    linarith

end OMA.R_Erdos86_erdos_86_R1_H2_R1
