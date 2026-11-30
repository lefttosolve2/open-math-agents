import OMAReductions.R_Erdos86_erdos_86_R1

/-!
# Reduction `Erdos86.erdos_86.R1.H2.R1` of step `Erdos86.erdos_86.R1.H2`

Credit: `@ryan-t-mitchell`

Reduces the sole remaining open step `Erdos86.erdos_86.R1.H2` of `R1` to two single-graph
degree-variance regimes, while proving unconditionally inside `main`:
1. Exact `Q_3` 3-star bound and mixed degree-star inequality for every `C_4`-free subgraph of `Q_n`:
   `4 * ∑ v, d(v) * (d(v) - 1) * (d(v) - 2) ≤ n * (n - 1) * (n - 2) * 2 ^ n` and
   `4 * (n - 2) * ∑ v, d(v) * (d(v) - 1) + ∑ v, d(v) * (d(v) - 1) * (d(v) - 2) ≤ 6 * (n - 1) * (n - 2) * e(H)`.
2. Kernel-verified `Q_3` flag-algebra SOS bound (Balogh–Hu–Lidický–Liu 2012):
   `e(H) < (60699 / 100000) * n * 2 ^ (n - 1)` for `n ≥ 100000`, settling `Erdos86.erdos_86.R1.H2`
   unconditionally for all `δ ≥ 107 / 1000` (within `0.0002` of the exact `Q_3` flag-algebra optimum `0.60679`).
3. Kernel-verified `Q_3` flag-algebra high-variance SOS bound (`S_2 - (61/100) E`):
   `48000000 * (n - 2) * S_2 - 29280000 * (n - 1) * (n - 2) * (2 * e(H)) ≤ 64920 * n * (n - 1) * (n - 2) * 2^n + 12823488 * n * (n - 1) * 2^n`,
   settling the high-variance regime `V ≥ (ε / 2) * n^2 * 2^n` unconditionally for all `ε ≥ 119 / 2000`
   (within `0.00023` of the exact `Q_3` flag-algebra high-variance optimum `0.05927`).

Splits the remaining open range into two independent single-graph hypotheses:
- `H1`: low degree-variance regime (`V < (ε / 2) * n^2 * 2^n`, `0 < ε < 107 / 1000`)
- `H2`: high degree-variance regime (`(ε / 2) * n^2 * 2^n ≤ V`, `0 < ε < 119 / 2000`)
both equipped with the proved `Q_3` 3-star bound, mixed degree-star inequality, and `Q_3` flag-algebra 2-star-edge ceiling.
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

private lemma card_distinct_pairs {n : ℕ} (s : Finset (Fin n)) :
    ((s ×ˢ s).filter fun p => p.1 ≠ p.2).card = s.card * (s.card - 1) := by
  rw [Finset.card_filter, Finset.sum_product]
  have h1 : ∀ i ∈ s, (∑ j ∈ s, if i ≠ j then (1 : ℕ) else 0) = s.card - 1 := by
    intro i hi
    rw [← Finset.card_filter]
    have hf : s.filter (fun j => i ≠ j) = s.erase i := by
      ext j; simp [Finset.mem_erase, eq_comm, and_comm]
    rw [hf, Finset.card_erase_of_mem hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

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

/- ### Q_3 Flag-Algebra Sum-of-Squares Engine (BHLL 2012 + High-Variance) -/

private def flagIdx (a b c : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

private def swapIdx (f : ℕ) : ℕ :=
  match f with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
  | 4 => 4 | 5 => 6 | 6 => 5 | 7 => 7
  | x => x

private lemma flagIdx_lt_eight (a b c : Bool) : flagIdx a b c < 8 := by
  cases a <;> cases b <;> cases c <;> decide

private lemma flagIdx_swap (a b c : Bool) : flagIdx b a c = swapIdx (flagIdx a b c) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma and4_false (a b c d : Bool)
    (h : ¬(a = true ∧ b = true ∧ c = true ∧ d = true)) : (a && b && c && d) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma or6_false (a b c d e f : Bool)
    (ha : a = false) (hb : b = false) (hc : c = false)
    (hd : d = false) (he : e = false) (hf : f = false) :
    (a || b || c || d || e || f) = false := by
  rw [ha, hb, hc, hd, he, hf]; rfl

private def edgeTerm (M0 M1 : ℕ → ℕ → ℤ) (e a1 b1 c1 a2 b2 c2 : Bool) : ℤ :=
  let f1 := flagIdx a1 b1 c1
  let f2 := flagIdx a2 b2 c2
  if e then M1 f1 f2 else M0 f1 f2

private def s2Vert (a b c : Bool) : ℤ :=
  let d : ℤ := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)
  d * (d - 1)

private lemma s2Vert_eq (a b c : Bool) :
    (if a = true ∧ b = true then (1 : ℤ) else 0) +
    (if a = true ∧ c = true then 1 else 0) +
    (if b = true ∧ a = true then 1 else 0) +
    (if b = true ∧ c = true then 1 else 0) +
    (if c = true ∧ a = true then 1 else 0) +
    (if c = true ∧ b = true then 1 else 0) = s2Vert a b c := by
  cases a <;> cases b <;> cases c <;> decide

private noncomputable def q2Flag {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j : Fin n) : ℕ :=
  let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
  flagIdx (decide (H.Adj v (flip v j)))
          (decide (H.Adj (flip v i) (flip (flip v i) j)))
          (decide (H.Adj (flip v j) (flip (flip v j) i)))

private lemma q2Flag_lt_eight {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j : Fin n) : q2Flag H v i j < 8 :=
  flagIdx_lt_eight _ _ _

private lemma q2Flag_flip {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    q2Flag H (Function.update v i (!v i)) i j = swapIdx (q2Flag H v i j) := by
  unfold q2Flag
  dsimp only
  have h1 : Function.update (Function.update v i (!v i)) i (!Function.update v i (!v i) i) = v :=
    flip_invol v i
  have h2 : Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) =
      Function.update (Function.update v j (!v j)) i (!Function.update v j (!v j) i) :=
    flip_comm v hij
  have h3 : H.Adj (Function.update (Function.update v j (!v j)) i (!Function.update v j (!v j) i))
      (Function.update (Function.update (Function.update v j (!v j)) i (!Function.update v j (!v j) i)) i
        (!Function.update (Function.update v j (!v j)) i (!Function.update v j (!v j) i) i)) ↔
      H.Adj (Function.update v j (!v j))
        (Function.update (Function.update v j (!v j)) i (!Function.update v j (!v j) i)) := by
    rw [flip_invol (Function.update v j (!v j)) i]
    exact SimpleGraph.adj_comm H _ _
  simp only [h1, h2, h3]
  exact flagIdx_swap _ _ _

private noncomputable def eTerm {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (M0 M1 : ℕ → ℕ → ℤ)
    (v : Fin n → Bool) (i j k : Fin n) : ℤ :=
  if H.Adj v (Function.update v i (!v i))
  then M1 (q2Flag H v i j) (q2Flag H v i k)
  else M0 (q2Flag H v i j) (q2Flag H v i k)

private lemma eTerm_comm {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (M0 M1 : ℕ → ℕ → ℤ)
    (hM0_sym : ∀ a b, a < 8 → b < 8 → M0 a b = M0 b a)
    (hM1_sym : ∀ a b, a < 8 → b < 8 → M1 a b = M1 b a)
    (v : Fin n → Bool) (i j k : Fin n) :
    eTerm H M0 M1 v i k j = eTerm H M0 M1 v i j k := by
  unfold eTerm
  split_ifs
  · exact hM1_sym _ _ (q2Flag_lt_eight H v i k) (q2Flag_lt_eight H v i j)
  · exact hM0_sym _ _ (q2Flag_lt_eight H v i k) (q2Flag_lt_eight H v i j)

private lemma eTerm_flip {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (M0 M1 : ℕ → ℕ → ℤ)
    (hM0_swap : ∀ a b, a < 8 → b < 8 → M0 (swapIdx a) (swapIdx b) = M0 a b)
    (hM1_swap : ∀ a b, a < 8 → b < 8 → M1 (swapIdx a) (swapIdx b) = M1 a b)
    (v : Fin n → Bool) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    eTerm H M0 M1 (Function.update v i (!v i)) i j k = eTerm H M0 M1 v i j k := by
  unfold eTerm
  have hadj : H.Adj (Function.update v i (!v i))
      (Function.update (Function.update v i (!v i)) i (!Function.update v i (!v i) i)) ↔
      H.Adj v (Function.update v i (!v i)) := by
    rw [flip_invol v i]
    exact SimpleGraph.adj_comm H _ _
  rw [q2Flag_flip H v hij, q2Flag_flip H v hik]
  simp only [hadj]
  split_ifs
  · exact hM1_swap _ _ (q2Flag_lt_eight H v i j) (q2Flag_lt_eight H v i k)
  · exact hM0_swap _ _ (q2Flag_lt_eight H v i j) (q2Flag_lt_eight H v i k)

private lemma q3_sos_lower_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (M0 M1 : ℕ → ℕ → ℤ) (V0 V1 : List (ℕ → ℤ)) (D : ℤ)
    (hM0 : ∀ a b, a < 8 → b < 8 → M0 a b = (V0.map fun w => w a * w b).sum)
    (hM1 : ∀ a b, a < 8 → b < 8 → M1 a b = (V1.map fun w => w a * w b).sum)
    (hD : ∀ a, a < 8 → M0 a a ≤ D ∧ M1 a a ≤ D) :
    -(D * (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n) ≤
      ∑ t ∈ (univ ×ˢ (univ ×ˢ univ) : Finset (Fin n × Fin n × Fin n)).filter
          (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2),
        ∑ v : Fin n → Bool, eTerm H M0 M1 v t.1 t.2.1 t.2.2 := by
  let T : Finset (Fin n × Fin n × Fin n) :=
    (univ ×ˢ (univ ×ˢ univ)).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  have hpoint : ∀ (v : Fin n → Bool) (i : Fin n),
      -(D * ((n - 1 : ℕ) : ℤ)) ≤
        ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, eTerm H M0 M1 v i j k := by
    intro v i
    let s : Finset (Fin n) := univ.erase i
    have hscard : s.card = n - 1 := by
      simp [s]
    have hinner : ∀ (V : List (ℕ → ℤ)) (M : ℕ → ℕ → ℤ),
        (∀ a b, a < 8 → b < 8 → M a b = (V.map fun w => w a * w b).sum) →
        (∀ a, a < 8 → M a a ≤ D) →
        -(D * ((n - 1 : ℕ) : ℤ)) ≤
          ∑ j ∈ s, ∑ k ∈ s.erase j, M (q2Flag H v i j) (q2Flag H v i k) := by
      intro V M hM hMD
      have hsq : (0 : ℤ) ≤ (V.map fun w => (∑ j ∈ s, w (q2Flag H v i j)) ^ 2).sum := by
        apply List.sum_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
        exact sq_nonneg _
      have hexp : (V.map fun w => (∑ j ∈ s, w (q2Flag H v i j)) ^ 2).sum =
          ∑ j ∈ s, ∑ k ∈ s, M (q2Flag H v i j) (q2Flag H v i k) := by
        have h1 : ∀ w : ℕ → ℤ,
            (∑ j ∈ s, w (q2Flag H v i j)) ^ 2 =
              ∑ j ∈ s, ∑ k ∈ s, w (q2Flag H v i j) * w (q2Flag H v i k) := by
          intro w
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
        simp_rw [h1]
        have hlist_sum : ∀ (L : List (ℕ → ℤ)),
            (L.map fun w => ∑ j ∈ s, ∑ k ∈ s, w (q2Flag H v i j) * w (q2Flag H v i k)).sum =
              ∑ j ∈ s, ∑ k ∈ s, (L.map fun w => w (q2Flag H v i j) * w (q2Flag H v i k)).sum := by
          intro L
          induction L with
          | nil => simp
          | cons w ws ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            simp_rw [← Finset.sum_add_distrib]
        rw [hlist_sum V]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        exact (hM _ _ (q2Flag_lt_eight H v i j) (q2Flag_lt_eight H v i k)).symm
      have hsplit : ∑ j ∈ s, ∑ k ∈ s, M (q2Flag H v i j) (q2Flag H v i k) =
          (∑ j ∈ s, M (q2Flag H v i j) (q2Flag H v i j)) +
          (∑ j ∈ s, ∑ k ∈ s.erase j, M (q2Flag H v i j) (q2Flag H v i k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        exact (Finset.add_sum_erase s (fun k => M (q2Flag H v i j) (q2Flag H v i k)) hj).symm
      have hdiag : ∑ j ∈ s, M (q2Flag H v i j) (q2Flag H v i j) ≤ D * ((n - 1 : ℕ) : ℤ) := by
        calc ∑ j ∈ s, M (q2Flag H v i j) (q2Flag H v i j)
            ≤ ∑ _j ∈ s, D := Finset.sum_le_sum fun j _ => hMD _ (q2Flag_lt_eight H v i j)
          _ = D * ((n - 1 : ℕ) : ℤ) := by rw [Finset.sum_const, hscard, nsmul_eq_mul, mul_comm]
      linarith
    by_cases hadj : H.Adj v (Function.update v i (!v i))
    · simpa only [eTerm, hadj, ite_true] using hinner V1 M1 hM1 (fun a ha => (hD a ha).2)
    · simpa only [eTerm, hadj, ite_false] using hinner V0 M0 hM0 (fun a ha => (hD a ha).1)
  have hsum_all : -(D * (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n) ≤
      ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
        eTerm H M0 M1 v i j k := by
    calc -(D * (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n)
        = ∑ _v : Fin n → Bool, ∑ _i : Fin n, -(D * ((n - 1 : ℕ) : ℤ)) := by
          simp [Fintype.card_pi, Fintype.card_bool]; ring
      _ ≤ ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
            eTerm H M0 M1 v i j k := by
          refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => hpoint v i
  have hrew : (∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
        eTerm H M0 M1 v i j k) =
      ∑ t ∈ T, ∑ v : Fin n → Bool, eTerm H M0 M1 v t.1 t.2.1 t.2.2 := by
    rw [Finset.sum_comm (s := T)]
    refine Finset.sum_congr rfl fun v _ => ?_
    symm
    have hT : T = univ.biUnion (fun i : Fin n => (univ.erase i).biUnion (fun j : Fin n =>
        ((univ.erase i).erase j).image (fun k => (i, j, k)))) := by
      ext ⟨i, j, k⟩
      simp only [T, mem_filter, mem_product, mem_univ, true_and, and_true, mem_biUnion, mem_erase,
        mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨hij, hjk, hik⟩
        exact ⟨i, j, hij.symm, k, ⟨hjk.symm, hik.symm⟩, rfl, rfl, rfl⟩
      · rintro ⟨i', j', hj'i', k', ⟨hk'j', hk'i'⟩, rfl, rfl, rfl⟩
        exact ⟨hj'i'.symm, hk'j'.symm, hk'i'.symm⟩
    rw [hT, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_image]
        intro a _ b _ hab; exact (Prod.mk.inj (Prod.mk.inj hab).2).2
      · intro j1 _ j2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨k1, _, rfl⟩
        rcases mem_image.mp hx2 with ⟨k2, _, h2⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
    · intro i1 _ i2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_biUnion.mp hx1 with ⟨j1, _, hj1⟩
      rcases mem_image.mp hj1 with ⟨k1, _, rfl⟩
      rcases mem_biUnion.mp hx2 with ⟨j2, _, hj2⟩
      rcases mem_image.mp hj2 with ⟨k2, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  linarith

private lemma q3_flag_upper_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H)
    (M0 M1 : ℕ → ℕ → ℤ) (aS2 aE aSos B : ℤ)
    (hM0_sym : ∀ a b, a < 8 → b < 8 → M0 a b = M0 b a)
    (hM1_sym : ∀ a b, a < 8 → b < 8 → M1 a b = M1 b a)
    (hM0_swap : ∀ a b, a < 8 → b < 8 → M0 (swapIdx a) (swapIdx b) = M0 a b)
    (hM1_swap : ∀ a b, a < 8 → b < 8 → M1 (swapIdx a) (swapIdx b) = M1 a b)
    (hbool : ∀ i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 : Bool,
      ¬(i00 = true ∧ i10 = true ∧ j00 = true ∧ j10 = true) →
      ¬(i01 = true ∧ i11 = true ∧ j01 = true ∧ j11 = true) →
      ¬(i00 = true ∧ i01 = true ∧ k00 = true ∧ k10 = true) →
      ¬(i10 = true ∧ i11 = true ∧ k01 = true ∧ k11 = true) →
      ¬(j00 = true ∧ j01 = true ∧ k00 = true ∧ k01 = true) →
      ¬(j10 = true ∧ j11 = true ∧ k10 = true ∧ k11 = true) →
      aS2 * (s2Vert i00 j00 k00 + s2Vert i01 j01 k00 + s2Vert i10 j00 k01 + s2Vert i11 j01 k01 +
             s2Vert i00 j10 k10 + s2Vert i01 j11 k10 + s2Vert i10 j10 k11 + s2Vert i11 j11 k11) +
      4 * aE * ((if i00 then (1 : ℤ) else 0) + (if i01 then 1 else 0) + (if i10 then 1 else 0) +
                (if i11 then 1 else 0) + (if j00 then 1 else 0) + (if j01 then 1 else 0) +
                (if j10 then 1 else 0) + (if j11 then 1 else 0) + (if k00 then 1 else 0) +
                (if k01 then 1 else 0) + (if k10 then 1 else 0) + (if k11 then 1 else 0)) +
      4 * aSos * (edgeTerm M0 M1 i00 j00 j10 i10 k00 k10 i01 +
                  edgeTerm M0 M1 i01 j01 j11 i11 k00 k10 i00 +
                  edgeTerm M0 M1 i10 j00 j10 i00 k01 k11 i11 +
                  edgeTerm M0 M1 i11 j01 j11 i01 k01 k11 i10 +
                  edgeTerm M0 M1 j00 i00 i10 j10 k00 k01 j01 +
                  edgeTerm M0 M1 j01 i01 i11 j11 k00 k01 j00 +
                  edgeTerm M0 M1 j10 i00 i10 j00 k10 k11 j11 +
                  edgeTerm M0 M1 j11 i01 i11 j01 k10 k11 j10 +
                  edgeTerm M0 M1 k00 i00 i01 k10 j00 j01 k01 +
                  edgeTerm M0 M1 k01 i10 i11 k11 j00 j01 k00 +
                  edgeTerm M0 M1 k10 i00 i01 k00 j10 j11 k11 +
                  edgeTerm M0 M1 k11 i10 i11 k01 j10 j11 k10) ≤ B) :
    48 * (aS2 * (((n - 2 : ℕ) : ℤ) * ∑ v : Fin n → Bool, ((H.degree v : ℤ) * ((H.degree v : ℤ) - 1))) +
          aE * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ))) +
          aSos * ∑ t ∈ (univ ×ˢ (univ ×ˢ univ) : Finset (Fin n × Fin n × Fin n)).filter
              (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2),
            ∑ v : Fin n → Bool, eTerm H M0 M1 v t.1 t.2.1 t.2.2) ≤
      B * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n) := by
  let T : Finset (Fin n × Fin n × Fin n) :=
    (univ ×ˢ (univ ×ˢ univ)).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  let flip : (Fin n → Bool) → Fin n → (Fin n → Bool) := fun v r => Function.update v r (!v r)
  let g : (Fin n → Bool) → Fin n → Fin n → Fin n → ℤ := fun v a b c =>
    aS2 * (if H.Adj v (flip v a) ∧ H.Adj v (flip v b) then (1 : ℤ) else 0) +
    aE * (if H.Adj v (flip v a) then (1 : ℤ) else 0) +
    aSos * eTerm H M0 M1 v a b c
  have hTcard : T.card = n * (n - 1) * (n - 2) := by
    simpa [T] using card_distinct_triples (univ : Finset (Fin n))
  have horbit_triple : ∀ {i j k : Fin n}, i ≠ j → j ≠ k → i ≠ k →
      8 * ∑ v : Fin n → Bool,
        (g v i j k + g v i k j + g v j i k + g v j k i + g v k i j + g v k j i) ≤
        B * (2 : ℤ) ^ n := by
    intro i j k hij hjk hik
    let act : Bool → Bool → Bool → (Fin n → Bool) → (Fin n → Bool) := fun a b c v =>
      let v1 := if a then flip v i else v
      let v2 := if b then flip v1 j else v1
      if c then flip v2 k else v2
    have hsum_act : ∀ (f : (Fin n → Bool) → ℤ) (a b c : Bool),
        ∑ v : Fin n → Bool, f (act a b c v) = ∑ v : Fin n → Bool, f v := by
      intro f a b c
      dsimp only [act]
      have h1 : ∀ (h : (Fin n → Bool) → ℤ),
          ∑ v : Fin n → Bool, h (if c then flip v k else v) = ∑ v : Fin n → Bool, h v := by
        intro h; cases c
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]; exact sum_flip k h
      have h2 : ∀ (h : (Fin n → Bool) → ℤ),
          ∑ v : Fin n → Bool, h (if b then flip v j else v) = ∑ v : Fin n → Bool, h v := by
        intro h; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]; exact sum_flip j h
      have h3 : ∀ (h : (Fin n → Bool) → ℤ),
          ∑ v : Fin n → Bool, h (if a then flip v i else v) = ∑ v : Fin n → Bool, h v := by
        intro h; cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]; exact sum_flip i h
      calc ∑ v, f (if c then flip (if b then flip (if a then flip v i else v) j else if a then flip v i else v) k
              else if b then flip (if a then flip v i else v) j else if a then flip v i else v)
          = ∑ v, f (if c then flip (if b then flip v j else v) k else if b then flip v j else v) :=
              h3 (fun u => f (if c then flip (if b then flip u j else u) k else if b then flip u j else u))
        _ = ∑ v, f (if c then flip v k else v) :=
              h2 (fun u => f (if c then flip u k else u))
        _ = ∑ v, f v := h1 f
    let G6 : (Fin n → Bool) → ℤ := fun u =>
      g u i j k + g u i k j + g u j i k + g u j k i + g u k i j + g u k j i
    have hL : 8 * (∑ v : Fin n → Bool, G6 v) =
        ∑ v : Fin n → Bool,
          (G6 (act false false false v) + G6 (act false false true v) +
           G6 (act false true false v) + G6 (act false true true v) +
           G6 (act true false false v) + G6 (act true false true v) +
           G6 (act true true false v) + G6 (act true true true v)) := by
      simp only [Finset.sum_add_distrib, hsum_act G6]; ring
    rw [hL]
    calc _ ≤ ∑ _v : Fin n → Bool, B := Finset.sum_le_sum fun v _ => by
          have hact_i : ∀ b c : Bool, act true b c v = flip (act false b c v) i := by
            intro b c; cases b <;> cases c
            · rfl
            · exact flip_comm v hik
            · exact flip_comm v hij
            · change flip (flip (flip v i) j) k = flip (flip (flip v j) k) i
              dsimp only [flip]
              rw [flip_comm v hij, flip_comm (Function.update v j (!v j)) hik]
          have hact_j : ∀ a c : Bool, act a true c v = flip (act a false c v) j := by
            intro a c; cases a <;> cases c
            · rfl
            · exact flip_comm v hjk
            · rfl
            · exact flip_comm (flip v i) hjk
          have hact_k : ∀ a b : Bool, act a b true v = flip (act a b false v) k := by
            intro a b; cases a <;> cases b <;> rfl
          have hadj_sym : ∀ u r, H.Adj (flip u r) (flip (flip u r) r) ↔ H.Adj u (flip u r) := by
            intro u r; dsimp only [flip]; rw [flip_invol u r]; exact SimpleGraph.adj_comm H _ _
          let ei : Bool → Bool → Bool := fun b c => decide (H.Adj (act false b c v) (flip (act false b c v) i))
          let ej : Bool → Bool → Bool := fun a c => decide (H.Adj (act a false c v) (flip (act a false c v) j))
          let ek : Bool → Bool → Bool := fun a b => decide (H.Adj (act a b false v) (flip (act a b false v) k))
          have hi : ∀ a b c : Bool,
              H.Adj (act a b c v) (flip (act a b c v) i) ↔ ei b c = true := by
            intro a b c; dsimp only [ei]; rw [decide_eq_true_eq]
            cases a
            · rfl
            · rw [hact_i b c]; exact hadj_sym (act false b c v) i
          have hj : ∀ a b c : Bool,
              H.Adj (act a b c v) (flip (act a b c v) j) ↔ ej a c = true := by
            intro a b c; dsimp only [ej]; rw [decide_eq_true_eq]
            cases b
            · rfl
            · rw [hact_j a c]; exact hadj_sym (act a false c v) j
          have hk : ∀ a b c : Bool,
              H.Adj (act a b c v) (flip (act a b c v) k) ↔ ek a b = true := by
            intro a b c; dsimp only [ek]; rw [decide_eq_true_eq]
            cases c
            · rfl
            · rw [hact_k a b]; exact hadj_sym (act a b false v) k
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
          -- Relate q2Flag on act a b c v to ei, ej, ek
          have hfi : ∀ a b c : Bool, flip (act a b c v) i = act (!a) b c v := by
            intro a b c; cases a
            · exact (hact_i b c).symm
            · rw [hact_i b c]; exact flip_invol (act false b c v) i
          have hfj : ∀ a b c : Bool, flip (act a b c v) j = act a (!b) c v := by
            intro a b c; cases b
            · exact (hact_j a c).symm
            · rw [hact_j a c]; exact flip_invol (act a false c v) j
          have hfk : ∀ a b c : Bool, flip (act a b c v) k = act a b (!c) v := by
            intro a b c; cases c
            · exact (hact_k a b).symm
            · rw [hact_k a b]; exact flip_invol (act a b false v) k
          have hfl_ij : ∀ a b c : Bool,
              q2Flag H (act a b c v) i j = flagIdx (ej a c) (ej (!a) c) (ei (!b) c) := by
            intro a b c; unfold q2Flag; dsimp only
            congr 1
            · change decide (H.Adj (act a b c v) (flip (act a b c v) j)) = ej a c
              rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hj a b c
            · change decide (H.Adj (flip (act a b c v) i) (flip (flip (act a b c v) i) j)) = ej (!a) c
              rw [hfi, Bool.eq_iff_iff, decide_eq_true_eq]; exact hj (!a) b c
            · change decide (H.Adj (flip (act a b c v) j) (flip (flip (act a b c v) j) i)) = ei (!b) c
              rw [hfj, Bool.eq_iff_iff, decide_eq_true_eq]; exact hi a (!b) c
          have hfl_ik : ∀ a b c : Bool,
              q2Flag H (act a b c v) i k = flagIdx (ek a b) (ek (!a) b) (ei b (!c)) := by
            intro a b c; unfold q2Flag; dsimp only
            congr 1
            · change decide (H.Adj (act a b c v) (flip (act a b c v) k)) = ek a b
              rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hk a b c
            · change decide (H.Adj (flip (act a b c v) i) (flip (flip (act a b c v) i) k)) = ek (!a) b
              rw [hfi, Bool.eq_iff_iff, decide_eq_true_eq]; exact hk (!a) b c
            · change decide (H.Adj (flip (act a b c v) k) (flip (flip (act a b c v) k) i)) = ei b (!c)
              rw [hfk, Bool.eq_iff_iff, decide_eq_true_eq]; exact hi a b (!c)
          have hfl_ji : ∀ a b c : Bool,
              q2Flag H (act a b c v) j i = flagIdx (ei b c) (ei (!b) c) (ej (!a) c) := by
            intro a b c; unfold q2Flag; dsimp only
            congr 1
            · change decide (H.Adj (act a b c v) (flip (act a b c v) i)) = ei b c
              rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hi a b c
            · change decide (H.Adj (flip (act a b c v) j) (flip (flip (act a b c v) j) i)) = ei (!b) c
              rw [hfj, Bool.eq_iff_iff, decide_eq_true_eq]; exact hi a (!b) c
            · change decide (H.Adj (flip (act a b c v) i) (flip (flip (act a b c v) i) j)) = ej (!a) c
              rw [hfi, Bool.eq_iff_iff, decide_eq_true_eq]; exact hj (!a) b c
          have hfl_jk : ∀ a b c : Bool,
              q2Flag H (act a b c v) j k = flagIdx (ek a b) (ek a (!b)) (ej a (!c)) := by
            intro a b c; unfold q2Flag; dsimp only
            congr 1
            · change decide (H.Adj (act a b c v) (flip (act a b c v) k)) = ek a b
              rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hk a b c
            · change decide (H.Adj (flip (act a b c v) j) (flip (flip (act a b c v) j) k)) = ek a (!b)
              rw [hfj, Bool.eq_iff_iff, decide_eq_true_eq]; exact hk a (!b) c
            · change decide (H.Adj (flip (act a b c v) k) (flip (flip (act a b c v) k) j)) = ej a (!c)
              rw [hfk, Bool.eq_iff_iff, decide_eq_true_eq]; exact hj a b (!c)
          have hfl_ki : ∀ a b c : Bool,
              q2Flag H (act a b c v) k i = flagIdx (ei b c) (ei b (!c)) (ek (!a) b) := by
            intro a b c; unfold q2Flag; dsimp only
            congr 1
            · change decide (H.Adj (act a b c v) (flip (act a b c v) i)) = ei b c
              rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hi a b c
            · change decide (H.Adj (flip (act a b c v) k) (flip (flip (act a b c v) k) i)) = ei b (!c)
              rw [hfk, Bool.eq_iff_iff, decide_eq_true_eq]; exact hi a b (!c)
            · change decide (H.Adj (flip (act a b c v) i) (flip (flip (act a b c v) i) k)) = ek (!a) b
              rw [hfi, Bool.eq_iff_iff, decide_eq_true_eq]; exact hk (!a) b c
          have hfl_kj : ∀ a b c : Bool,
              q2Flag H (act a b c v) k j = flagIdx (ej a c) (ej a (!c)) (ek a (!b)) := by
            intro a b c; unfold q2Flag; dsimp only
            congr 1
            · change decide (H.Adj (act a b c v) (flip (act a b c v) j)) = ej a c
              rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hj a b c
            · change decide (H.Adj (flip (act a b c v) k) (flip (flip (act a b c v) k) j)) = ej a (!c)
              rw [hfk, Bool.eq_iff_iff, decide_eq_true_eq]; exact hj a b (!c)
            · change decide (H.Adj (flip (act a b c v) j) (flip (flip (act a b c v) j) k)) = ek a (!b)
              rw [hfj, Bool.eq_iff_iff, decide_eq_true_eq]; exact hk a (!b) c
          -- Evaluate G6 at each of the 8 vertices
          have hG6_eq : ∀ a b c : Bool,
              G6 (act a b c v) =
                aS2 * s2Vert (ei b c) (ej a c) (ek a b) +
                2 * aE * ((if ei b c then (1 : ℤ) else 0) + (if ej a c then 1 else 0) + (if ek a b then 1 else 0)) +
                2 * aSos * (edgeTerm M0 M1 (ei b c) (ej a c) (ej (!a) c) (ei (!b) c) (ek a b) (ek (!a) b) (ei b (!c)) +
                            edgeTerm M0 M1 (ej a c) (ei b c) (ei (!b) c) (ej (!a) c) (ek a b) (ek a (!b)) (ej a (!c)) +
                            edgeTerm M0 M1 (ek a b) (ei b c) (ei b (!c)) (ek (!a) b) (ej a c) (ej a (!c)) (ek a (!b))) := by
            intro a b c
            dsimp only [G6, g]
            rw [eTerm_comm H M0 M1 hM0_sym hM1_sym (act a b c v) i j k,
                eTerm_comm H M0 M1 hM0_sym hM1_sym (act a b c v) j i k,
                eTerm_comm H M0 M1 hM0_sym hM1_sym (act a b c v) k i j]
            have he1 : eTerm H M0 M1 (act a b c v) i j k =
                edgeTerm M0 M1 (ei b c) (ej a c) (ej (!a) c) (ei (!b) c) (ek a b) (ek (!a) b) (ei b (!c)) := by
              unfold eTerm edgeTerm; dsimp only; rw [hfl_ij, hfl_ik]
              change (if H.Adj (act a b c v) (flip (act a b c v) i) then _ else _) = _
              simp only [hi]
            have he2 : eTerm H M0 M1 (act a b c v) j i k =
                edgeTerm M0 M1 (ej a c) (ei b c) (ei (!b) c) (ej (!a) c) (ek a b) (ek a (!b)) (ej a (!c)) := by
              unfold eTerm edgeTerm; dsimp only; rw [hfl_ji, hfl_jk]
              change (if H.Adj (act a b c v) (flip (act a b c v) j) then _ else _) = _
              simp only [hj]
            have he3 : eTerm H M0 M1 (act a b c v) k i j =
                edgeTerm M0 M1 (ek a b) (ei b c) (ei b (!c)) (ek (!a) b) (ej a c) (ej a (!c)) (ek a (!b)) := by
              unfold eTerm edgeTerm; dsimp only; rw [hfl_ki, hfl_kj]
              change (if H.Adj (act a b c v) (flip (act a b c v) k) then _ else _) = _
              simp only [hk]
            rw [he1, he2, he3]
            simp only [hi, hj, hk]
            have hs2 := s2Vert_eq (ei b c) (ej a c) (ek a b)
            rw [← hs2]; ring
          have hedge_swap : ∀ e a1 b1 c1 a2 b2 c2 : Bool,
              edgeTerm M0 M1 e b1 a1 c1 b2 a2 c2 = edgeTerm M0 M1 e a1 b1 c1 a2 b2 c2 := by
            intro e a1 b1 c1 a2 b2 c2
            unfold edgeTerm; dsimp only
            rw [flagIdx_swap a1 b1 c1, flagIdx_swap a2 b2 c2]
            split_ifs
            · exact hM1_swap _ _ (flagIdx_lt_eight _ _ _) (flagIdx_lt_eight _ _ _)
            · exact hM0_swap _ _ (flagIdx_lt_eight _ _ _) (flagIdx_lt_eight _ _ _)
          have hbound := hbool
            (ei false false) (ei false true) (ei true false) (ei true true)
            (ej false false) (ej false true) (ej true false) (ej true true)
            (ek false false) (ek false true) (ek true false) (ek true true)
            (hc4_ij false) (hc4_ij true) (hc4_ik false) (hc4_ik true) (hc4_jk false) (hc4_jk true)
          rw [hG6_eq false false false, hG6_eq false false true,
              hG6_eq false true false, hG6_eq false true true,
              hG6_eq true false false, hG6_eq true false true,
              hG6_eq true true false, hG6_eq true true true]
          simp only [Bool.not_false, Bool.not_true]
          rw [hedge_swap (ei false false) (ej false false) (ej true false) (ei true false) (ek false false) (ek true false) (ei false true),
              hedge_swap (ei false true) (ej false true) (ej true true) (ei true true) (ek false false) (ek true false) (ei false false),
              hedge_swap (ei true false) (ej false false) (ej true false) (ei false false) (ek false true) (ek true true) (ei true true),
              hedge_swap (ei true true) (ej false true) (ej true true) (ei false true) (ek false true) (ek true true) (ei true false),
              hedge_swap (ej false false) (ei false false) (ei true false) (ej true false) (ek false false) (ek false true) (ej false true),
              hedge_swap (ej false true) (ei false true) (ei true true) (ej true true) (ek false false) (ek false true) (ej false false),
              hedge_swap (ej true false) (ei false false) (ei true false) (ej false false) (ek true false) (ek true true) (ej true true),
              hedge_swap (ej true true) (ei false true) (ei true true) (ej false true) (ek true false) (ek true true) (ej true false),
              hedge_swap (ek false false) (ei false false) (ei false true) (ek true false) (ej false false) (ej false true) (ek false true),
              hedge_swap (ek false true) (ei true false) (ei true true) (ek true true) (ej false false) (ej false true) (ek false false),
              hedge_swap (ek true false) (ei false false) (ei false true) (ek false false) (ej true false) (ej true true) (ek true true),
              hedge_swap (ek true true) (ei true false) (ei true true) (ek false true) (ej true false) (ej true true) (ek true false)]
          linarith
      _ = B * (2 : ℤ) ^ n := by simp [Fintype.card_pi, Fintype.card_bool, mul_comm]
  -- Sum over all (i, j, k) ∈ T
  have hsumT : 8 * ∑ t ∈ T, ∑ v : Fin n → Bool,
      (g v t.1 t.2.1 t.2.2 + g v t.1 t.2.2 t.2.1 + g v t.2.1 t.1 t.2.2 +
       g v t.2.1 t.2.2 t.1 + g v t.2.2 t.1 t.2.1 + g v t.2.2 t.2.1 t.1) ≤
      B * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n) := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ T, 8 * ∑ v : Fin n → Bool,
          (g v t.1 t.2.1 t.2.2 + g v t.1 t.2.2 t.2.1 + g v t.2.1 t.1 t.2.2 +
           g v t.2.1 t.2.2 t.1 + g v t.2.2 t.1 t.2.1 + g v t.2.2 t.2.1 t.1)
        ≤ ∑ _t ∈ T, B * (2 : ℤ) ^ n := Finset.sum_le_sum fun t ht => by
          obtain ⟨hij, hjk, hik⟩ := (mem_filter.mp ht).2
          exact horbit_triple hij hjk hik
      _ = B * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul, hTcard]; push_cast; ring
  have hperm_eq : ∀ (σ : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n))
      (σinv : (Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n)),
      (∀ t ∈ T, σ t ∈ T) → (∀ t ∈ T, σinv t ∈ T) →
      (∀ t ∈ T, σinv (σ t) = t) → (∀ t ∈ T, σ (σinv t) = t) →
      (∑ t ∈ T, ∑ v : Fin n → Bool, g v (σ t).1 (σ t).2.1 (σ t).2.2) =
        ∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2 := by
    intro σ σinv h1 h2 h3 h4
    exact Finset.sum_bij (fun t _ => σ t) h1 (fun a ha b hb hab => by
      have := congrArg σinv hab; rwa [h3 a ha, h3 b hb] at this)
      (fun b hb => ⟨σinv b, h2 b hb, h4 b hb⟩) (fun _ _ => rfl)
  have hp1 : (∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.2 t.2.1) =
      ∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2 :=
    hperm_eq (fun t => (t.1, t.2.2, t.2.1)) (fun t => (t.1, t.2.2, t.2.1))
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hp2 : (∑ t ∈ T, ∑ v : Fin n → Bool, g v t.2.1 t.1 t.2.2) =
      ∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2 :=
    hperm_eq (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2))
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hp3 : (∑ t ∈ T, ∑ v : Fin n → Bool, g v t.2.1 t.2.2 t.1) =
      ∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2 :=
    hperm_eq (fun t => (t.2.1, t.2.2, t.1)) (fun t => (t.2.2, t.1, t.2.1))
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hp4 : (∑ t ∈ T, ∑ v : Fin n → Bool, g v t.2.2 t.1 t.2.1) =
      ∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2 :=
    hperm_eq (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1))
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hp5 : (∑ t ∈ T, ∑ v : Fin n → Bool, g v t.2.2 t.2.1 t.1) =
      ∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2 :=
    hperm_eq (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun t ht => by simp only [T, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have h48 : 48 * (∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2) ≤
      B * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n) := by
    have h6 : ∑ t ∈ T, ∑ v : Fin n → Bool,
        (g v t.1 t.2.1 t.2.2 + g v t.1 t.2.2 t.2.1 + g v t.2.1 t.1 t.2.2 +
         g v t.2.1 t.2.2 t.1 + g v t.2.2 t.1 t.2.1 + g v t.2.2 t.2.1 t.1) =
        6 * ∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2 := by
      simp only [Finset.sum_add_distrib, hp1, hp2, hp3, hp4, hp5]; ring
    rw [h6] at hsumT; linarith
  -- Expand ∑ t ∈ T, ∑ v, g v t.1 t.2.1 t.2.2 into S2, E, and eTerm
  have hsum_s2 : (∑ t ∈ T, ∑ v : Fin n → Bool,
        if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) then (1 : ℤ) else 0) =
      ((n - 2 : ℕ) : ℤ) * ∑ v : Fin n → Bool, ((H.degree v : ℤ) * ((H.degree v : ℤ) - 1)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hnat : (∑ t ∈ T, if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) then (1 : ℕ) else 0) =
        (n - 2) * (H.degree v * (H.degree v - 1)) := by
      let P : Finset (Fin n × Fin n) := (univ ×ˢ univ).filter fun p => p.1 ≠ p.2
      have hcard_erase2 : ∀ (i j : Fin n), i ≠ j → ((univ.erase i).erase j).card = n - 2 := by
        intro i j hij
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
            Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        omega
      have hT_eq : T = P.biUnion (fun p => ((univ.erase p.1).erase p.2).image fun k => (p.1, p.2, k)) := by
        ext ⟨i, j, k⟩
        simp only [T, P, mem_filter, mem_product, mem_univ, true_and, and_true, mem_biUnion, mem_image,
          mem_erase, Prod.mk.injEq]
        constructor
        · intro ⟨hij, hjk, hik⟩; exact ⟨(i, j), hij, k, ⟨hjk.symm, hik.symm⟩, rfl, rfl, rfl⟩
        · rintro ⟨⟨i', j'⟩, hij', k', ⟨hk'j', hk'i'⟩, rfl, rfl, rfl⟩; exact ⟨hij', hk'j'.symm, hk'i'.symm⟩
      rw [hT_eq, Finset.sum_biUnion]
      · have hstep : ∀ p ∈ P,
            (∑ x ∈ ((univ.erase p.1).erase p.2).image (fun k => (p.1, p.2, k)),
              if H.Adj v (flip v x.1) ∧ H.Adj v (flip v x.2.1) then (1 : ℕ) else 0) =
            (n - 2) * (if H.Adj v (flip v p.1) ∧ H.Adj v (flip v p.2) then 1 else 0) := by
          intro p hp
          rw [Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj (Prod.mk.inj hab).2).2)]
          exact (Finset.sum_const_nat (m := if H.Adj v (flip v p.1) ∧ H.Adj v (flip v p.2) then 1 else 0)
            (fun _ _ => rfl)).trans (by rw [hcard_erase2 p.1 p.2 (mem_filter.mp hp).2])
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        congr 1
        let s : Finset (Fin n) := univ.filter fun i => H.Adj v (flip v i)
        rw [degree_eq_card_flip H hH v]
        change _ = s.card * (s.card - 1)
        rw [← card_distinct_pairs s, ← Finset.card_filter]
        congr 1; ext ⟨i, j⟩
        simp only [P, s, mem_filter, mem_product, mem_univ, true_and]; tauto
      · intro p1 _ p2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨k1, _, rfl⟩
        rcases mem_image.mp hx2 with ⟨k2, _, h2⟩
        exact hne (Prod.ext (Prod.mk.inj h2).1.symm (Prod.mk.inj (Prod.mk.inj h2).2).1.symm)
    have hcast : ((∑ t ∈ T, if H.Adj v (flip v t.1) ∧ H.Adj v (flip v t.2.1) then (1 : ℕ) else 0 : ℕ) : ℤ) =
        ((n - 2 : ℕ) : ℤ) * ((H.degree v : ℤ) * ((H.degree v : ℤ) - 1)) := by
      rw [hnat]; push_cast
      cases hdv : H.degree v with
      | zero => simp
      | succ d => push_cast; ring
    simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using hcast
  have hsum_e : (∑ t ∈ T, ∑ v : Fin n → Bool, if H.Adj v (flip v t.1) then (1 : ℤ) else 0) =
      ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ)) := by
    have hnat : (∑ t ∈ T, ∑ v : Fin n → Bool, if H.Adj v (flip v t.1) then (1 : ℕ) else 0) =
        (n - 1) * (n - 2) * (2 * H.edgeSet.ncard) := by
      rw [← sum_degree_eq_twice_ncard H, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcard_p : ∀ i : Fin n,
          (((univ.erase i) ×ˢ (univ.erase i)).filter fun p : Fin n × Fin n => p.1 ≠ p.2).card =
            (n - 1) * (n - 2) := by
        intro i
        rw [card_distinct_pairs, Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.sub_sub]
      have hT_eq : T = univ.biUnion (fun i : Fin n =>
          (((univ.erase i) ×ˢ (univ.erase i)).filter fun p : Fin n × Fin n => p.1 ≠ p.2).image
            fun p => (i, p.1, p.2)) := by
        ext ⟨i, j, k⟩
        simp only [T, mem_filter, mem_product, mem_univ, true_and, and_true, mem_biUnion, mem_image,
          mem_erase, Prod.mk.injEq]
        constructor
        · intro ⟨hij, hjk, hik⟩; exact ⟨i, (j, k), ⟨⟨hij.symm, hik.symm⟩, hjk⟩, rfl, rfl, rfl⟩
        · rintro ⟨i', ⟨j', k'⟩, ⟨⟨hj'i', hk'i'⟩, hj'k'⟩, rfl, rfl, rfl⟩
          exact ⟨hj'i'.symm, hj'k', hk'i'.symm⟩
      rw [hT_eq, Finset.sum_biUnion]
      · have hstep : ∀ i : Fin n,
            (∑ x ∈ (((univ.erase i) ×ˢ (univ.erase i)).filter fun p : Fin n × Fin n => p.1 ≠ p.2).image
                (fun p => (i, p.1, p.2)), if H.Adj v (flip v x.1) then (1 : ℕ) else 0) =
            (n - 1) * (n - 2) * (if H.Adj v (flip v i) then 1 else 0) := by
          intro i
          rw [Finset.sum_image (fun a _ b _ hab => Prod.ext (Prod.mk.inj (Prod.mk.inj hab).2).1
              (Prod.mk.inj (Prod.mk.inj hab).2).2)]
          exact (Finset.sum_const_nat (m := if H.Adj v (flip v i) then 1 else 0)
            (fun _ _ => rfl)).trans (by rw [hcard_p i])
        rw [Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.mul_sum,
            degree_eq_card_flip H hH v, ← Finset.card_filter]
      · intro i1 _ i2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨p1, _, rfl⟩
        rcases mem_image.mp hx2 with ⟨p2, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    have hcast : ((∑ t ∈ T, ∑ v : Fin n → Bool, if H.Adj v (flip v t.1) then (1 : ℕ) else 0 : ℕ) : ℤ) =
        ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ)) := by
      rw [hnat]; push_cast; ring
    simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using hcast
  have hexp_g : (∑ t ∈ T, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2) =
      aS2 * (((n - 2 : ℕ) : ℤ) * ∑ v : Fin n → Bool, ((H.degree v : ℤ) * ((H.degree v : ℤ) - 1))) +
      aE * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ))) +
      aSos * ∑ t ∈ T, ∑ v : Fin n → Bool, eTerm H M0 M1 v t.1 t.2.1 t.2.2 := by
    dsimp only [g]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_s2, hsum_e]
  rw [← hexp_g]
  exact h48

/- #### Certificate 1: Balogh-Hu-Lidicky-Liu (2012) Q_3 flag algebra (`pi_Q(C_4) <= 0.606873`) -/

private def V0_h1 : List (ℕ → ℤ) := [
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (-4896 : ℤ) | 2 => (4896 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (-3217 : ℤ) | 6 => (3217 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (-3026 : ℤ) | 1 => (2501 : ℤ) | 2 => (2501 : ℤ) | 3 => (3267 : ℤ) | 4 => (-1319 : ℤ) | 5 => (1245 : ℤ) | 6 => (1245 : ℤ) | 7 => (-572 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (905 : ℤ) | 2 => (-905 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (-1377 : ℤ) | 6 => (1377 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (-743 : ℤ) | 1 => (-591 : ℤ) | 2 => (-591 : ℤ) | 3 => (273 : ℤ) | 4 => (-1013 : ℤ) | 5 => (-409 : ℤ) | 6 => (-409 : ℤ) | 7 => (878 : ℤ) | _ => 0)
]

private def V1_h1 : List (ℕ → ℤ) := [
  (fun x => match x with | 0 => (-5185 : ℤ) | 1 => (-876 : ℤ) | 2 => (-876 : ℤ) | 3 => (3747 : ℤ) | 4 => (-69 : ℤ) | 5 => (-1212 : ℤ) | 6 => (-1212 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (-3618 : ℤ) | 2 => (3618 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (-1454 : ℤ) | 6 => (1454 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (-77 : ℤ) | 1 => (-26 : ℤ) | 2 => (-26 : ℤ) | 3 => (-93 : ℤ) | 4 => (-1925 : ℤ) | 5 => (96 : ℤ) | 6 => (96 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (-291 : ℤ) | 2 => (291 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (725 : ℤ) | 6 => (-725 : ℤ) | 7 => (0 : ℤ) | _ => 0)
]

private def M0_h1 (a b : ℕ) : ℤ :=
  match a, b with
  | 0, 0 => 9708725 | 0, 1 => -7128913 | 0, 2 => -7128913 | 0, 3 => -10088781 | 0, 4 => 4743953 | 0, 5 => -3463483 | 0, 6 => -3463483 | 0, 7 => 1078518
  | 1, 0 => -7128913 | 1, 1 => 31394123 | 1, 2 => -18185559 | 1, 3 => 8009424 | 1, 4 => -2700136 | 1, 5 => 17859711 | 1, 6 => -11148783 | 1, 7 => -1949470
  | 2, 0 => -7128913 | 2, 1 => -18185559 | 2, 2 => 31394123 | 2, 3 => 8009424 | 2, 4 => -2700136 | 2, 5 => -11148783 | 2, 6 => 17859711 | 2, 7 => -1949470
  | 3, 0 => -10088781 | 3, 1 => 8009424 | 3, 2 => 8009424 | 3, 3 => 10747818 | 3, 4 => -4585722 | 3, 5 => 3955758 | 3, 6 => 3955758 | 3, 7 => -1629030
  | 4, 0 => 4743953 | 4, 1 => -2700136 | 4, 2 => -2700136 | 4, 3 => -4585722 | 4, 4 => 2765930 | 4, 5 => -1227838 | 4, 6 => -1227838 | 4, 7 => -134946
  | 5, 0 => -3463483 | 5, 1 => 17859711 | 5, 2 => -11148783 | 5, 3 => 3955758 | 5, 4 => -1227838 | 5, 5 => 13962524 | 5, 6 => -10527912 | 5, 7 => -1071242
  | 6, 0 => -3463483 | 6, 1 => -11148783 | 6, 2 => 17859711 | 6, 3 => 3955758 | 6, 4 => -1227838 | 6, 5 => -10527912 | 6, 6 => 13962524 | 6, 7 => -1071242
  | 7, 0 => 1078518 | 7, 1 => -1949470 | 7, 2 => -1949470 | 7, 3 => -1629030 | 7, 4 => -134946 | 7, 5 => -1071242 | 7, 6 => -1071242 | 7, 7 => 1098068
  | _, _ => 0

private def M1_h1 (a b : ℕ) : ℤ :=
  match a, b with
  | 0, 0 => 26890154 | 0, 1 => 4544062 | 0, 2 => 4544062 | 0, 3 => -19421034 | 0, 4 => 505990 | 0, 5 => 6276828 | 0, 6 => 6276828 | 0, 7 => 0
  | 1, 0 => 4544062 | 1, 1 => 13942657 | 1, 2 => -12406553 | 1, 3 => -3279954 | 1, 4 => 110494 | 1, 5 => 6108813 | 1, 6 => -3990381 | 1, 7 => 0
  | 2, 0 => 4544062 | 2, 1 => -12406553 | 2, 2 => 13942657 | 2, 3 => -3279954 | 2, 4 => 110494 | 2, 5 => -3990381 | 2, 6 => 6108813 | 2, 7 => 0
  | 3, 0 => -19421034 | 3, 1 => -3279954 | 3, 2 => -3279954 | 3, 3 => 14048658 | 3, 4 => -79518 | 3, 5 => -4550292 | 3, 6 => -4550292 | 3, 7 => 0
  | 4, 0 => 505990 | 4, 1 => 110494 | 4, 2 => 110494 | 4, 3 => -79518 | 4, 4 => 3710386 | 4, 5 => -101172 | 4, 6 => -101172 | 4, 7 => 0
  | 5, 0 => 6276828 | 5, 1 => 6108813 | 5, 2 => -3990381 | 5, 3 => -4550292 | 5, 4 => -101172 | 5, 5 => 4117901 | 5, 6 => -1161581 | 5, 7 => 0
  | 6, 0 => 6276828 | 6, 1 => -3990381 | 6, 2 => 6108813 | 6, 3 => -4550292 | 6, 4 => -101172 | 6, 5 => -1161581 | 6, 6 => 4117901 | 6, 7 => 0
  | 7, 0 => 0 | 7, 1 => 0 | 7, 2 => 0 | 7, 3 => 0 | 7, 4 => 0 | 7, 5 => 0 | 7, 6 => 0 | 7, 7 => 0
  | _, _ => 0

private lemma M0_h1_eq : ∀ a b : Fin 8, M0_h1 a.val b.val = (V0_h1.map fun w => w a.val * w b.val).sum := by
  decide

private lemma M1_h1_eq : ∀ a b : Fin 8, M1_h1 a.val b.val = (V1_h1.map fun w => w a.val * w b.val).sum := by
  decide

private lemma M0_h1_sym : ∀ a b : Fin 8, M0_h1 a.val b.val = M0_h1 b.val a.val := by decide
private lemma M1_h1_sym : ∀ a b : Fin 8, M1_h1 a.val b.val = M1_h1 b.val a.val := by decide
private lemma M0_h1_swap : ∀ a b : Fin 8, M0_h1 (swapIdx a.val) (swapIdx b.val) = M0_h1 a.val b.val := by decide
private lemma M1_h1_swap : ∀ a b : Fin 8, M1_h1 (swapIdx a.val) (swapIdx b.val) = M1_h1 a.val b.val := by decide
private lemma M_h1_diag : ∀ a : Fin 8, M0_h1 a.val a.val ≤ 31394123 ∧ M1_h1 a.val a.val ≤ 31394123 := by decide

private def q3EvalH1 (i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 : Bool) : Bool :=
  if (i00 && i10 && j00 && j10) || (i01 && i11 && j01 && j11) ||
     (i00 && i01 && k00 && k10) || (i10 && i11 && k01 && k11) ||
     (j00 && j01 && k00 && k01) || (j10 && j11 && k10 && k11) then true
  else
    let eCnt : ℤ :=
      (if i00 then 1 else 0) + (if i01 then 1 else 0) + (if i10 then 1 else 0) + (if i11 then 1 else 0) +
      (if j00 then 1 else 0) + (if j01 then 1 else 0) + (if j10 then 1 else 0) + (if j11 then 1 else 0) +
      (if k00 then 1 else 0) + (if k01 then 1 else 0) + (if k10 then 1 else 0) + (if k11 then 1 else 0)
    let sos : ℤ :=
      edgeTerm M0_h1 M1_h1 i00 j00 j10 i10 k00 k10 i01 +
      edgeTerm M0_h1 M1_h1 i01 j01 j11 i11 k00 k10 i00 +
      edgeTerm M0_h1 M1_h1 i10 j00 j10 i00 k01 k11 i11 +
      edgeTerm M0_h1 M1_h1 i11 j01 j11 i01 k01 k11 i10 +
      edgeTerm M0_h1 M1_h1 j00 i00 i10 j10 k00 k01 j01 +
      edgeTerm M0_h1 M1_h1 j01 i01 i11 j11 k00 k01 j00 +
      edgeTerm M0_h1 M1_h1 j10 i00 i10 j00 k10 k11 j11 +
      edgeTerm M0_h1 M1_h1 j11 i01 i11 j01 k10 k11 j10 +
      edgeTerm M0_h1 M1_h1 k00 i00 i01 k10 j00 j01 k01 +
      edgeTerm M0_h1 M1_h1 k01 i10 i11 k11 j00 j01 k00 +
      edgeTerm M0_h1 M1_h1 k10 i00 i01 k00 j10 j11 k11 +
      edgeTerm M0_h1 M1_h1 k11 i10 i11 k01 j10 j11 k10
    decide (16000000 * eCnt + sos ≤ 116519484)

private lemma q3_bool_h1 :
    ∀ i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 : Bool,
      q3EvalH1 i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 = true := by
  decide

lemma c4_of_density_ge_60699 {n : ℕ} (hn : 100000 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (he : (60699 / 100000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H := by
  by_contra hfree
  have hup := q3_flag_upper_bound H hH hfree M0_h1 M1_h1 0 16000000 1 (4 * 116519484)
    (fun a b ha hb => M0_h1_sym ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a b ha hb => M1_h1_sym ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a b ha hb => M0_h1_swap ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a b ha hb => M1_h1_swap ⟨a, ha⟩ ⟨b, hb⟩)
    (by
      intro i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 h1 h2 h3 h4 h5 h6
      have hq := q3_bool_h1 i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11
      unfold q3EvalH1 at hq
      have hcond : ((i00 && i10 && j00 && j10) || (i01 && i11 && j01 && j11) ||
          (i00 && i01 && k00 && k10) || (i10 && i11 && k01 && k11) ||
          (j00 && j01 && k00 && k01) || (j10 && j11 && k10 && k11)) = false :=
        or6_false _ _ _ _ _ _ (and4_false _ _ _ _ h1) (and4_false _ _ _ _ h2)
          (and4_false _ _ _ _ h3) (and4_false _ _ _ _ h4)
          (and4_false _ _ _ _ h5) (and4_false _ _ _ _ h6)
      rw [hcond] at hq
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hq
      linarith)
  have hlo := q3_sos_lower_bound H M0_h1 M1_h1 V0_h1 V1_h1 31394123
    (fun a b ha hb => M0_h1_eq ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a b ha hb => M1_h1_eq ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a ha => M_h1_diag ⟨a, ha⟩)
  have hcomb : 192000000 * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ))) ≤
      116519484 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n) +
      12 * 31394123 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n) := by
    linarith
  have hcombR : (192000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (H.edgeSet.ncard : ℝ))) ≤
      116519484 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n) +
      376729476 * ((n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n) := by
    have h1 := Int.cast_le (R := ℝ).mpr hcomb
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (le_trans (by decide : 1 ≤ 100000) hn))
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      simpa using (Nat.cast_sub (R := ℝ) (le_trans (by decide : 2 ≤ 100000) hn))
    push_cast at h1
    rw [hn1, hn2] at h1
    linarith
  have h2pow : 2 * (2 : ℝ) ^ (n - 1 : ℕ) = (2 : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 100000) hn)]
  have he2 : (60699 / 100000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n ≤ 2 * (H.edgeSet.ncard : ℝ) := by
    rw [← h2pow]; linarith
  have hnR : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hpos_factor : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n := by positivity
  have hstep : (192000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((60699 / 100000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n)) ≤
      116519484 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n) +
      376729476 * ((n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n) := by
    have hmul : (192000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) * ((60699 / 100000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n) ≤
        (192000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) * (2 * (H.edgeSet.ncard : ℝ)) :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    linarith
  have hdiv : (192000000 : ℝ) * (60699 / 100000 : ℝ) * ((n : ℝ) - 2) ≤ 116519484 * ((n : ℝ) - 2) + 376729476 := by
    nlinarith only [hstep, hpos_factor]
  linarith

/- #### Certificate 2: High-variance Q_3 flag algebra (`S_2 - (61/100) E`, settles `ε >= 119/2000`) -/

private def V0_h2 : List (ℕ → ℤ) := [
  (fun x => match x with | 0 => (-35 : ℤ) | 1 => (423 : ℤ) | 2 => (423 : ℤ) | 3 => (1 : ℤ) | 4 => (119 : ℤ) | 5 => (266 : ℤ) | 6 => (266 : ℤ) | 7 => (-346 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (-85 : ℤ) | 2 => (85 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (301 : ℤ) | 6 => (-301 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (3 : ℤ) | 1 => (-6 : ℤ) | 2 => (-6 : ℤ) | 3 => (-1 : ℤ) | 4 => (237 : ℤ) | 5 => (-23 : ℤ) | 6 => (-23 : ℤ) | 7 => (30 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (120 : ℤ) | 2 => (-120 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (34 : ℤ) | 6 => (-34 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (-2 : ℤ) | 1 => (-15 : ℤ) | 2 => (-15 : ℤ) | 3 => (0 : ℤ) | 4 => (4 : ℤ) | 5 => (12 : ℤ) | 6 => (12 : ℤ) | 7 => (-16 : ℤ) | _ => 0)
]

private def V1_h2 : List (ℕ → ℤ) := [
  (fun x => match x with | 0 => (-343 : ℤ) | 1 => (0 : ℤ) | 2 => (0 : ℤ) | 3 => (510 : ℤ) | 4 => (181 : ℤ) | 5 => (-255 : ℤ) | 6 => (-255 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (-342 : ℤ) | 2 => (342 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (212 : ℤ) | 6 => (-212 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (125 : ℤ) | 2 => (-125 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (202 : ℤ) | 6 => (-202 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (110 : ℤ) | 1 => (0 : ℤ) | 2 => (0 : ℤ) | 3 => (84 : ℤ) | 4 => (-146 : ℤ) | 5 => (-42 : ℤ) | 6 => (-42 : ℤ) | 7 => (0 : ℤ) | _ => 0)
]

private def M0_h2 (a b : ℕ) : ℤ :=
  match a, b with
  | 0, 0 => 1238 | 0, 1 => -14793 | 0, 2 => -14793 | 0, 3 => -38 | 0, 4 => -3462 | 0, 5 => -9403 | 0, 6 => -9403 | 0, 7 => 12232
  | 1, 0 => -14793 | 1, 1 => 200815 | 1, 2 => 157565 | 1, 3 => 429 | 1, 4 => 48855 | 1, 5 => 90971 | 1, 6 => 133981 | 1, 7 => -146298
  | 2, 0 => -14793 | 2, 1 => 157565 | 2, 2 => 200815 | 2, 3 => 429 | 2, 4 => 48855 | 2, 5 => 133981 | 2, 6 => 90971 | 2, 7 => -146298
  | 3, 0 => -38 | 3, 1 => 429 | 3, 2 => 429 | 3, 3 => 2 | 3, 4 => -118 | 3, 5 => 289 | 3, 6 => 289 | 3, 7 => -376
  | 4, 0 => -3462 | 4, 1 => 48855 | 4, 2 => 48855 | 4, 3 => -118 | 4, 4 => 70346 | 4, 5 => 26251 | 4, 6 => 26251 | 4, 7 => -34128
  | 5, 0 => -9403 | 5, 1 => 90971 | 5, 2 => 133981 | 5, 3 => 289 | 5, 4 => 26251 | 5, 5 => 163186 | 5, 6 => -20328 | 5, 7 => -92918
  | 6, 0 => -9403 | 6, 1 => 133981 | 6, 2 => 90971 | 6, 3 => 289 | 6, 4 => 26251 | 6, 5 => -20328 | 6, 6 => 163186 | 6, 7 => -92918
  | 7, 0 => 12232 | 7, 1 => -146298 | 7, 2 => -146298 | 7, 3 => -376 | 7, 4 => -34128 | 7, 5 => -92918 | 7, 6 => -92918 | 7, 7 => 120872
  | _, _ => 0

private def M1_h2 (a b : ℕ) : ℤ :=
  match a, b with
  | 0, 0 => 129749 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => -165690 | 0, 4 => -78143 | 0, 5 => 82845 | 0, 6 => 82845 | 0, 7 => 0
  | 1, 0 => 0 | 1, 1 => 132589 | 1, 2 => -132589 | 1, 3 => 0 | 1, 4 => 0 | 1, 5 => -47254 | 1, 6 => 47254 | 1, 7 => 0
  | 2, 0 => 0 | 2, 1 => -132589 | 2, 2 => 132589 | 2, 3 => 0 | 2, 4 => 0 | 2, 5 => 47254 | 2, 6 => -47254 | 2, 7 => 0
  | 3, 0 => -165690 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 267156 | 3, 4 => 80046 | 3, 5 => -133578 | 3, 6 => -133578 | 3, 7 => 0
  | 4, 0 => -78143 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 80046 | 4, 4 => 54077 | 4, 5 => -40023 | 4, 6 => -40023 | 4, 7 => 0
  | 5, 0 => 82845 | 5, 1 => -47254 | 5, 2 => 47254 | 5, 3 => -133578 | 5, 4 => -40023 | 5, 5 => 152537 | 5, 6 => -18959 | 5, 7 => 0
  | 6, 0 => 82845 | 6, 1 => 47254 | 6, 2 => -47254 | 6, 3 => -133578 | 6, 4 => -40023 | 6, 5 => -18959 | 6, 6 => 152537 | 6, 7 => 0
  | 7, 0 => 0 | 7, 1 => 0 | 7, 2 => 0 | 7, 3 => 0 | 7, 4 => 0 | 7, 5 => 0 | 7, 6 => 0 | 7, 7 => 0
  | _, _ => 0

private lemma M0_h2_eq : ∀ a b : Fin 8, M0_h2 a.val b.val = (V0_h2.map fun w => w a.val * w b.val).sum := by
  decide

private lemma M1_h2_eq : ∀ a b : Fin 8, M1_h2 a.val b.val = (V1_h2.map fun w => w a.val * w b.val).sum := by
  decide

private lemma M0_h2_sym : ∀ a b : Fin 8, M0_h2 a.val b.val = M0_h2 b.val a.val := by decide
private lemma M1_h2_sym : ∀ a b : Fin 8, M1_h2 a.val b.val = M1_h2 b.val a.val := by decide
private lemma M0_h2_swap : ∀ a b : Fin 8, M0_h2 (swapIdx a.val) (swapIdx b.val) = M0_h2 a.val b.val := by decide
private lemma M1_h2_swap : ∀ a b : Fin 8, M1_h2 (swapIdx a.val) (swapIdx b.val) = M1_h2 a.val b.val := by decide
private lemma M_h2_diag : ∀ a : Fin 8, M0_h2 a.val a.val ≤ 267156 ∧ M1_h2 a.val a.val ≤ 267156 := by decide

private def q3EvalH2 (i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 : Bool) : Bool :=
  if (i00 && i10 && j00 && j10) || (i01 && i11 && j01 && j11) ||
     (i00 && i01 && k00 && k10) || (i10 && i11 && k01 && k11) ||
     (j00 && j01 && k00 && k01) || (j10 && j11 && k10 && k11) then true
  else
    let eCnt : ℤ :=
      (if i00 then 1 else 0) + (if i01 then 1 else 0) + (if i10 then 1 else 0) + (if i11 then 1 else 0) +
      (if j00 then 1 else 0) + (if j01 then 1 else 0) + (if j10 then 1 else 0) + (if j11 then 1 else 0) +
      (if k00 then 1 else 0) + (if k01 then 1 else 0) + (if k10 then 1 else 0) + (if k11 then 1 else 0)
    let s2 : ℤ :=
      s2Vert i00 j00 k00 + s2Vert i01 j01 k00 + s2Vert i10 j00 k01 + s2Vert i11 j01 k01 +
      s2Vert i00 j10 k10 + s2Vert i01 j11 k10 + s2Vert i10 j10 k11 + s2Vert i11 j11 k11
    let sos : ℤ :=
      edgeTerm M0_h2 M1_h2 i00 j00 j10 i10 k00 k10 i01 +
      edgeTerm M0_h2 M1_h2 i01 j01 j11 i11 k00 k10 i00 +
      edgeTerm M0_h2 M1_h2 i10 j00 j10 i00 k01 k11 i11 +
      edgeTerm M0_h2 M1_h2 i11 j01 j11 i01 k01 k11 i10 +
      edgeTerm M0_h2 M1_h2 j00 i00 i10 j10 k00 k01 j01 +
      edgeTerm M0_h2 M1_h2 j01 i01 i11 j11 k00 k01 j00 +
      edgeTerm M0_h2 M1_h2 j10 i00 i10 j00 k10 k11 j11 +
      edgeTerm M0_h2 M1_h2 j11 i01 i11 j01 k10 k11 j10 +
      edgeTerm M0_h2 M1_h2 k00 i00 i01 k10 j00 j01 k01 +
      edgeTerm M0_h2 M1_h2 k01 i10 i11 k11 j00 j01 k00 +
      edgeTerm M0_h2 M1_h2 k10 i00 i01 k00 j10 j11 k11 +
      edgeTerm M0_h2 M1_h2 k11 i10 i11 k01 j10 j11 k10
    decide (1000000 * s2 - 2440000 * eCnt + 4 * sos ≤ 64920)

private lemma q3_bool_h2 :
    ∀ i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 : Bool,
      q3EvalH2 i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 = true := by
  decide

lemma q3_flag_s2_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    48000000 * (((n - 2 : ℕ) : ℤ) * ∑ v : Fin n → Bool, ((H.degree v : ℤ) * ((H.degree v : ℤ) - 1))) -
      29280000 * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ))) ≤
      64920 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n) +
      12823488 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n) := by
  have hup := q3_flag_upper_bound H hH hfree M0_h2 M1_h2 1000000 (-610000) 1 64920
    (fun a b ha hb => M0_h2_sym ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a b ha hb => M1_h2_sym ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a b ha hb => M0_h2_swap ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a b ha hb => M1_h2_swap ⟨a, ha⟩ ⟨b, hb⟩)
    (by
      intro i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11 h1 h2 h3 h4 h5 h6
      have hq := q3_bool_h2 i00 i01 i10 i11 j00 j01 j10 j11 k00 k01 k10 k11
      unfold q3EvalH2 at hq
      have hcond : ((i00 && i10 && j00 && j10) || (i01 && i11 && j01 && j11) ||
          (i00 && i01 && k00 && k10) || (i10 && i11 && k01 && k11) ||
          (j00 && j01 && k00 && k01) || (j10 && j11 && k10 && k11)) = false :=
        or6_false _ _ _ _ _ _ (and4_false _ _ _ _ h1) (and4_false _ _ _ _ h2)
          (and4_false _ _ _ _ h3) (and4_false _ _ _ _ h4)
          (and4_false _ _ _ _ h5) (and4_false _ _ _ _ h6)
      rw [hcond] at hq
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hq
      linarith)
  have hlo := q3_sos_lower_bound H M0_h2 M1_h2 V0_h2 V1_h2 267156
    (fun a b ha hb => M0_h2_eq ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a b ha hb => M1_h2_eq ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a ha => M_h2_diag ⟨a, ha⟩)
  linarith

lemma c4_of_high_var_eps_ge_595 {n : ℕ} (hn : 10000 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    {ε : ℝ} (hε : (119 / 2000 : ℝ) ≤ ε)
    (he : (1 / 2 + ε) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ))
    (hV : (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤
      ∑ v : Fin n → Bool, ((H.degree v : ℝ) - 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n) ^ 2) :
    cycleGraph 4 ⊑ H := by
  by_contra hfree
  have hcomb := q3_flag_s2_bound H hH hfree
  have hcombR : (48000000 : ℝ) * (((n : ℝ) - 2) * ∑ v : Fin n → Bool, ((H.degree v : ℝ) * ((H.degree v : ℝ) - 1))) -
      29280000 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (H.edgeSet.ncard : ℝ))) ≤
      64920 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n) +
      12823488 * ((n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n) := by
    have h1 := Int.cast_le (R := ℝ).mpr hcomb
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (le_trans (by decide : 1 ≤ 10000) hn))
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      simpa using (Nat.cast_sub (R := ℝ) (le_trans (by decide : 2 ≤ 10000) hn))
    push_cast at h1
    rw [hn1, hn2] at h1
    linarith
  set dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
  set V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_deg : ∑ v : Fin n → Bool, (H.degree v : ℝ) = dbar * (2 : ℝ) ^ n := by
    have hnat : ∑ v : Fin n → Bool, H.degree v = 2 * H.edgeSet.ncard := sum_degree_eq_twice_ncard H
    have hR : ∑ v : Fin n → Bool, (H.degree v : ℝ) = 2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hnat
    rw [hR]; dsimp only [dbar]; field_simp
  have hsum_sq : ∑ v : Fin n → Bool, (H.degree v : ℝ) ^ 2 = dbar ^ 2 * (2 : ℝ) ^ n + V := by
    have hVexp : V = (∑ v : Fin n → Bool, (H.degree v : ℝ) ^ 2) -
        2 * dbar * (∑ v : Fin n → Bool, (H.degree v : ℝ)) + dbar ^ 2 * (2 : ℝ) ^ n := by
      dsimp only [V]
      have h1 : ∀ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2 =
          (H.degree v : ℝ) ^ 2 - 2 * dbar * (H.degree v : ℝ) + dbar ^ 2 := fun v => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Fintype.card_pi, Fintype.card_bool, mul_comm]
    rw [hsum_deg] at hVexp; linarith
  have hS2_eq : ∑ v : Fin n → Bool, ((H.degree v : ℝ) * ((H.degree v : ℝ) - 1)) =
      dbar ^ 2 * (2 : ℝ) ^ n + V - dbar * (2 : ℝ) ^ n := by
    have h1 : ∀ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) =
        (H.degree v : ℝ) ^ 2 - (H.degree v : ℝ) := fun v => by ring
    simp_rw [h1, Finset.sum_sub_distrib]
    linarith [hsum_sq, hsum_deg]
  have h2e : 2 * (H.edgeSet.ncard : ℝ) = dbar * (2 : ℝ) ^ n := by
    dsimp only [dbar]; field_simp
  have h2pow : 2 * (2 : ℝ) ^ (n - 1 : ℕ) = (2 : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 10000) hn)]
  have hdbar_lb : (1 / 2 + ε) * (n : ℝ) ≤ dbar := by
    have h1 : (1 / 2 + ε) * (n : ℝ) * (2 : ℝ) ^ n ≤ dbar * (2 : ℝ) ^ n := by
      rw [← h2e, ← h2pow]; linarith
    nlinarith only [h1, h2pos]
  have hV_lb : (119 / 4000 : ℝ) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ V := by
    have h1 : (119 / 4000 : ℝ) ≤ ε / 2 := by linarith
    have h2 : (119 / 4000 : ℝ) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤ (ε / 2) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hdbar_lb2 : (1119 / 2000 : ℝ) * (n : ℝ) ≤ dbar := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith only [hdbar_lb, hε, hn0]
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  rw [hS2_eq, h2e] at hcombR
  have hstep1 : (48000000 : ℝ) * (((n : ℝ) - 2) * (dbar ^ 2 + (119 / 4000 : ℝ) * (n : ℝ) ^ 2 - dbar)) * (2 : ℝ) ^ n -
      29280000 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * dbar) * (2 : ℝ) ^ n ≤
      (64920 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) + 12823488 * ((n : ℝ) * ((n : ℝ) - 1))) * (2 : ℝ) ^ n := by
    nlinarith only [hcombR, hV_lb, hnm2]
  have hdiv : (48000000 : ℝ) * (((n : ℝ) - 2) * (dbar ^ 2 + (119 / 4000 : ℝ) * (n : ℝ) ^ 2 - dbar)) -
      29280000 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * dbar) ≤
      64920 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) + 12823488 * ((n : ℝ) * ((n : ℝ) - 1)) := by
    nlinarith only [hstep1, h2pos]
  -- Write dbar = (1119/2000)*n + t with t >= 0; the quadratic in t is strictly increasing!
  set t : ℝ := dbar - (1119 / 2000 : ℝ) * (n : ℝ)
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hdbar_eq : dbar = (1119 / 2000 : ℝ) * (n : ℝ) + t := by dsimp only [t]; ring
  rw [hdbar_eq] at hdiv
  have hquad : (48000000 : ℝ) * (((n : ℝ) - 2) * (((1119 / 2000 : ℝ) * (n : ℝ) + t) ^ 2 + (119 / 4000 : ℝ) * (n : ℝ) ^ 2 - ((1119 / 2000 : ℝ) * (n : ℝ) + t))) -
      29280000 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((1119 / 2000 : ℝ) * (n : ℝ) + t)) -
      (64920 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) + 12823488 * ((n : ℝ) * ((n : ℝ) - 1))) =
      ((6852 : ℝ) * (n : ℝ) ^ 3 - 23246112 * (n : ℝ) ^ 2 + 33641328 * (n : ℝ)) +
      t * ((24432000 : ℝ) * (n : ℝ) ^ 2 - 67584000 * (n : ℝ) + 37440000) +
      t ^ 2 * ((48000000 : ℝ) * ((n : ℝ) - 2)) := by ring
  have hc0 : (0 : ℝ) < (6852 : ℝ) * (n : ℝ) ^ 3 - 23246112 * (n : ℝ) ^ 2 + 33641328 * (n : ℝ) := by
    nlinarith only [hnR]
  have hc1 : (0 : ℝ) ≤ (24432000 : ℝ) * (n : ℝ) ^ 2 - 67584000 * (n : ℝ) + 37440000 := by
    nlinarith only [hnR]
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith only [hdiv, hquad, hc0, hc1, ht, ht2, hnm2]

/- ### Reduction hypotheses H1 and H2 -/

/-- Low degree-variance regime (`0 < ε < 107 / 1000`, `V < (ε / 2) * n^2 * 2^n`) for a single
maximal `C_4`-free subgraph of `Q_n`, equipped with both proved `Q_3` degree-star bounds and
the proved `Q_3` flag-algebra 2-star-edge ceiling. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 107 / 1000 → ∀ᶠ n : ℕ in atTop,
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
      48000000 * (((n - 2 : ℕ) : ℤ) * ∑ v : Fin n → Bool, ((G.degree v : ℤ) * ((G.degree v : ℤ) - 1))) -
        29280000 * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (G.edgeSet.ncard : ℤ))) ≤
        64920 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n) +
        12823488 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n) →
      V < (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n →
      cycleGraph 4 ⊑ G

/-- High degree-variance regime (`0 < ε < 119 / 2000`, `(ε / 2) * n^2 * 2^n ≤ V`) for a single
maximal `C_4`-free subgraph of `Q_n`, equipped with both proved `Q_3` degree-star bounds and
the proved `Q_3` flag-algebra 2-star-edge ceiling. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 119 / 2000 → ∀ᶠ n : ℕ in atTop,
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
      48000000 * (((n - 2 : ℕ) : ℤ) * ∑ v : Fin n → Bool, ((G.degree v : ℤ) * ((G.degree v : ℤ) - 1))) -
        29280000 * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (G.edgeSet.ncard : ℤ))) ≤
        64920 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n) +
        12823488 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n) →
      (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ V →
      cycleGraph 4 ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1.H2 := by
  intro h1 h2 δ hδ
  by_cases hbig : (107 / 1000 : ℝ) ≤ δ
  · refine ⟨100000, fun L R hL hR hLfree hRfree _ _ => ?_⟩
    refine ⟨0, Fin.elim0, Fin.elim0, fun ⟨_, i⟩ => i.elim0, fun j => j.elim0, ?_⟩
    have hLlt : (L.edgeSet.ncard : ℝ) < (60699 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 - 1 : ℕ) := by
      by_contra hge
      exact hLfree (c4_of_density_ge_60699 le_rfl L hL (le_of_not_gt hge))
    have hRlt : (R.edgeSet.ncard : ℝ) < (60699 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 - 1 : ℕ) := by
      by_contra hge
      exact hRfree (c4_of_density_ge_60699 le_rfl R hR (le_of_not_gt hge))
    have h2pow : 2 * (2 : ℝ) ^ (100000 - 1 : ℕ) = (2 : ℝ) ^ (100000 : ℕ) := by
      rw [← pow_succ']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (100000 : ℕ) := by positivity
    have hsum : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) <
        (60699 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 : ℕ) := by
      have hadd := add_lt_add hLlt hRlt
      have hrhs : (60699 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 - 1 : ℕ) +
          (60699 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 - 1 : ℕ) =
          (60699 / 100000 : ℝ) * (100000 : ℝ) * (2 : ℝ) ^ (100000 : ℕ) := by
        rw [← two_mul, ← mul_assoc, mul_comm 2, mul_assoc, mul_assoc, h2pow, ← mul_assoc]
      exact lt_of_lt_of_eq hadd hrhs
    have hcoef : (60699 / 100000 : ℝ) * (100000 : ℝ) + 1 ≤ (1 / 2 + δ) * ((100000 : ℝ) + 1) := by
      linarith
    have h1 : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) + (2 : ℝ) ^ (100000 : ℕ) ≤
        ((60699 / 100000 : ℝ) * (100000 : ℝ) + 1) * (2 : ℝ) ^ (100000 : ℕ) := by
      rw [add_mul, one_mul]
      gcongr
    have h2 : ((60699 / 100000 : ℝ) * (100000 : ℝ) + 1) * (2 : ℝ) ^ (100000 : ℕ) ≤
        (1 / 2 + δ) * ((100000 : ℝ) + 1) * (2 : ℝ) ^ (100000 : ℕ) :=
      mul_le_mul_of_nonneg_right hcoef h2pos.le
    push_cast
    simpa [add_zero] using le_trans h1 h2
  · push Not at hbig
    set ε : ℝ := (99 / 100 : ℝ) * δ
    have hεpos : 0 < ε := by dsimp only [ε]; linarith
    have hεlt : ε < 107 / 1000 := by dsimp only [ε]; linarith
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
      by_cases hε595 : (119 / 2000 : ℝ) ≤ ε
      · filter_upwards [(eventually_ge_atTop 10000).and (h1 ε hεpos hεlt)] with m ⟨hm, hm1⟩
        intro G hG hGfree hGmax
        by_contra hge
        have hle := le_of_not_gt hge
        have ⟨hb1, hb2⟩ := q3_degree_bounds G hG hGfree
        have hb3 := q3_flag_s2_bound G hG hGfree
        set dbar : ℝ := 2 * (G.edgeSet.ncard : ℝ) / (2 : ℝ) ^ m
        set V : ℝ := ∑ v : Fin m → Bool, ((G.degree v : ℝ) - dbar) ^ 2
        by_cases hlow : V < (ε / 2) * (m : ℝ) ^ 2 * (2 : ℝ) ^ m
        · exact hGfree (hm1 G hG hGmax hle hb1 hb2 hb3 hlow)
        · exact hGfree (c4_of_high_var_eps_ge_595 hm G hG hε595 hle (le_of_not_gt hlow))
      · push Not at hε595
        filter_upwards [(h1 ε hεpos hεlt).and (h2 ε hεpos hε595)] with m ⟨hm1, hm2⟩
        intro G hG hGfree hGmax
        by_contra hge
        have hle := le_of_not_gt hge
        have ⟨hb1, hb2⟩ := q3_degree_bounds G hG hGfree
        have hb3 := q3_flag_s2_bound G hG hGfree
        set dbar : ℝ := 2 * (G.edgeSet.ncard : ℝ) / (2 : ℝ) ^ m
        set V : ℝ := ∑ v : Fin m → Bool, ((G.degree v : ℝ) - dbar) ^ 2
        by_cases hlow : V < (ε / 2) * (m : ℝ) ^ 2 * (2 : ℝ) ^ m
        · exact hGfree (hm1 G hG hGmax hle hb1 hb2 hb3 hlow)
        · exact hGfree (hm2 G hG hGmax hle hb1 hb2 hb3 (le_of_not_gt hlow))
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
