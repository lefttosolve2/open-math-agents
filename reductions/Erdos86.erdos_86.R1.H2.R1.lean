import OMAReductions.R_Erdos86_erdos_86_R1

/-!
# Reduction `Erdos86.erdos_86.R1.H2.R1` of step `Erdos86.erdos_86.R1.H2`

Credit: `@ryan-t-mitchell`

Reduces the sole remaining open step `Erdos86.erdos_86.R1.H2` of `R1` to two single-graph
degree-variance regimes, while proving unconditionally inside `main`:
1. Exact `Q_3` 3-star bound and mixed degree-star inequality for every `C_4`-free subgraph of `Q_n`:
   `4 * ∑ v, d(v) * (d(v) - 1) * (d(v) - 2) ≤ n * (n - 1) * (n - 2) * 2 ^ n` and
   `4 * (n - 2) * ∑ v, d(v) * (d(v) - 1) + ∑ v, d(v) * (d(v) - 1) * (d(v) - 2) ≤ 6 * (n - 1) * (n - 2) * e(H)`.
2. Kernel-verified `Q_4` spectral-gap flag-algebra SOS bound (beating the exact `Q_3` flag-algebra
   ceiling `0.6067944`):
   `e(H) < (605999 / 1000000) * n * 2 ^ (n - 1)` for `n ≥ 2000000`, settling `Erdos86.erdos_86.R1.H2`
   unconditionally for all `δ ≥ 53 / 500` (`0.1060`).
3. Kernel-verified `Q_3` flag-algebra high-variance SOS bound (`S_2 - (61/100) E`):
   `48000000 * (n - 2) * S_2 - 29280000 * (n - 1) * (n - 2) * (2 * e(H)) ≤ 64920 * n * (n - 1) * (n - 2) * 2^n + 12823488 * n * (n - 1) * 2^n`,
   settling the high-variance regime `V ≥ (ε / 2) * n^2 * 2^n` unconditionally for all `ε ≥ 119 / 2000`
   (within `0.00023` of the exact `Q_3` flag-algebra high-variance optimum `0.05927`).

Splits the remaining open range into two independent single-graph hypotheses:
- `H1`: low degree-variance regime (`V < (ε / 2) * n^2 * 2^n`, `0 < ε < 53 / 500`)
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

/- #### Certificate 1: Q_4 Spectral-Gap Flag-Algebra Certificate (`pi_Q(C_4) <= 0.605998 < 606/1000`) -/

private def V0_q4 : List (ℕ → ℤ) := [
  (fun x => match x with | 0 => (-1 : ℤ) | 1 => (0 : ℤ) | 2 => (0 : ℤ) | 3 => (0 : ℤ) | 4 => (-1 : ℤ) | 5 => (-2 : ℤ) | 6 => (-2 : ℤ) | 7 => (-4 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (48 : ℤ) | 1 => (14 : ℤ) | 2 => (14 : ℤ) | 3 => (11 : ℤ) | 4 => (-42 : ℤ) | 5 => (-10 : ℤ) | 6 => (-10 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (20 : ℤ) | 1 => (9 : ℤ) | 2 => (9 : ℤ) | 3 => (91 : ℤ) | 4 => (83 : ℤ) | 5 => (-60 : ℤ) | 6 => (-60 : ℤ) | 7 => (41 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (491 : ℤ) | 1 => (-705 : ℤ) | 2 => (-705 : ℤ) | 3 => (961 : ℤ) | 4 => (79 : ℤ) | 5 => (542 : ℤ) | 6 => (542 : ℤ) | 7 => (-648 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (4857 : ℤ) | 1 => (4709 : ℤ) | 2 => (4709 : ℤ) | 3 => (-2626 : ℤ) | 4 => (6826 : ℤ) | 5 => (2381 : ℤ) | 6 => (2381 : ℤ) | 7 => (-5635 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (-10458 : ℤ) | 1 => (8805 : ℤ) | 2 => (8805 : ℤ) | 3 => (12087 : ℤ) | 4 => (-5066 : ℤ) | 5 => (4467 : ℤ) | 6 => (4467 : ℤ) | 7 => (-2292 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (3918 : ℤ) | 2 => (-3918 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (-5763 : ℤ) | 6 => (5763 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (-16426 : ℤ) | 2 => (16426 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (-11166 : ℤ) | 6 => (11166 : ℤ) | 7 => (0 : ℤ) | _ => 0)
]

private def V1_q4 : List (ℕ → ℤ) := [
  (fun x => match x with | 0 => (19 : ℤ) | 1 => (52 : ℤ) | 2 => (52 : ℤ) | 3 => (20 : ℤ) | 4 => (-6 : ℤ) | 5 => (-49 : ℤ) | 6 => (-49 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (-713 : ℤ) | 1 => (-119 : ℤ) | 2 => (-119 : ℤ) | 3 => (251 : ℤ) | 4 => (-3944 : ℤ) | 5 => (24 : ℤ) | 6 => (24 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (-16140 : ℤ) | 1 => (-2603 : ℤ) | 2 => (-2603 : ℤ) | 3 => (11804 : ℤ) | 4 => (3778 : ℤ) | 5 => (-3874 : ℤ) | 6 => (-3874 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (3144 : ℤ) | 2 => (-3144 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (-5048 : ℤ) | 6 => (5048 : ℤ) | 7 => (0 : ℤ) | _ => 0),
  (fun x => match x with | 0 => (0 : ℤ) | 1 => (-12798 : ℤ) | 2 => (12798 : ℤ) | 3 => (0 : ℤ) | 4 => (0 : ℤ) | 5 => (-7971 : ℤ) | 6 => (7971 : ℤ) | 7 => (0 : ℤ) | _ => 0)
]

private def M0_q4 (a b : ℕ) : ℤ := match a, b with
  | 0, 0 => 133203999 | 0, 1 => -69556380 | 0, 2 => -69556380 | 0, 3 => -138686129 | 0, 4 => 86172544 | 0, 5 => -34886925 | 0, 6 => -34886925 | 0, 7 => -3716803
  | 1, 0 => -69556380 | 1, 1 => 385364208 | 1, 2 => -184964192 | 1, 3 => 93383669 | 1, 4 => -12518032 | 1, 5 => 210994556 | 1, 6 => -110672008 | 1, 7 => -46259066
  | 2, 0 => -69556380 | 2, 1 => -184964192 | 2, 2 => 385364208 | 2, 3 => 93383669 | 2, 4 => -12518032 | 2, 5 => -110672008 | 2, 6 => 210994556 | 2, 7 => -46259066
  | 3, 0 => -138686129 | 3, 1 => 93383669 | 3, 2 => 93383669 | 3, 3 => 153923368 | 3, 4 => -79074808 | 3, 5 => 48255415 | 3, 6 => 48255415 | 3, 7 => -13524891
  | 4, 0 => 86172544 | 4, 1 => -12518032 | 4, 2 => -12518032 | 4, 3 => -79074808 | 4, 4 => 72273527 | 4, 5 => -6338856 | 4, 6 => -6338856 | 4, 7 => -26901023
  | 5, 0 => -34886925 | 5, 1 => 210994556 | 5, 2 => -110672008 | 5, 3 => 48255415 | 5, 4 => -6338856 | 5, 5 => 183812443 | 5, 6 => -131971007 | 5, 7 => -24008967
  | 6, 0 => -34886925 | 6, 1 => -110672008 | 6, 2 => 210994556 | 6, 3 => 48255415 | 6, 4 => -6338856 | 6, 5 => -131971007 | 6, 6 => 183812443 | 6, 7 => -24008967
  | 7, 0 => -3716803 | 7, 1 => -46259066 | 7, 2 => -46259066 | 7, 3 => -13524891 | 7, 4 => -26901023 | 7, 5 => -24008967 | 7, 6 => -24008967 | 7, 7 => 37428090
  | _, _ => 0
private def M1_q4 (a b : ℕ) : ℤ := match a, b with
  | 0, 0 => 261008330 | 0, 1 => 42098255 | 0, 2 => 42098255 | 0, 3 => -190695143 | 0, 4 => -58164962 | 0, 5 => 62508317 | 0, 6 => 62508317 | 0, 7 => 0
  | 1, 0 => 42098255 | 1, 1 => 180466014 | 1, 2 => -166881066 | 1, 3 => -30754641 | 1, 4 => -9365110 | 1, 5 => 96220564 | 1, 6 => -76063328 | 1, 7 => 0
  | 2, 0 => 42098255 | 2, 1 => -166881066 | 2, 2 => 180466014 | 2, 3 => -30754641 | 2, 4 => -9365110 | 2, 5 => -76063328 | 2, 6 => 96220564 | 2, 7 => 0
  | 3, 0 => -190695143 | 3, 1 => -30754641 | 3, 2 => -30754641 | 3, 3 => 139397817 | 3, 4 => 43605448 | 3, 5 => -45723652 | 3, 6 => -45723652 | 3, 7 => 0
  | 4, 0 => -58164962 | 4, 1 => -9365110 | 4, 2 => -9365110 | 4, 3 => 43605448 | 4, 4 => 29828456 | 4, 5 => -14730334 | 4, 6 => -14730334 | 4, 7 => 0
  | 5, 0 => 62508317 | 5, 1 => 96220564 | 5, 2 => -76063328 | 5, 3 => -45723652 | 5, 4 => -14730334 | 5, 5 => 104029998 | 5, 6 => -74008292 | 5, 7 => 0
  | 6, 0 => 62508317 | 6, 1 => -76063328 | 6, 2 => 96220564 | 6, 3 => -45723652 | 6, 4 => -14730334 | 6, 5 => -74008292 | 6, 6 => 104029998 | 6, 7 => 0
  | 7, 0 => 0 | 7, 1 => 0 | 7, 2 => 0 | 7, 3 => 0 | 7, 4 => 0 | 7, 5 => 0 | 7, 6 => 0 | 7, 7 => 0
  | _, _ => 0

private lemma M0_q4_eq : ∀ a b : Fin 8, M0_q4 a.val b.val = (V0_q4.map fun w => w a.val * w b.val).sum := by decide
private lemma M1_q4_eq : ∀ a b : Fin 8, M1_q4 a.val b.val = (V1_q4.map fun w => w a.val * w b.val).sum := by decide
private lemma M0_q4_sym : ∀ a b : Fin 8, M0_q4 a.val b.val = M0_q4 b.val a.val := by decide
private lemma M1_q4_sym : ∀ a b : Fin 8, M1_q4 a.val b.val = M1_q4 b.val a.val := by decide
private lemma M0_q4_swap : ∀ a b : Fin 8, M0_q4 (swapIdx a.val) (swapIdx b.val) = M0_q4 a.val b.val := by decide
private lemma M1_q4_swap : ∀ a b : Fin 8, M1_q4 (swapIdx a.val) (swapIdx b.val) = M1_q4 a.val b.val := by decide
private lemma M_q4_diag : ∀ a : Fin 8, M0_q4 a.val a.val ≤ 385364208 ∧ M1_q4 a.val a.val ≤ 385364208 := by decide

private def etQ4 (e a1 b1 c1 a2 b2 c2 : ℕ) : ℤ :=
  let f1 := a1 + 2 * b1 + 4 * c1
  let f2 := a2 + 2 * b2 + 4 * c2
  if e == 1 then M1_q4 f1 f2 else M0_q4 f1 f2

private def scoreQ3Exact (m : ℕ) : ℤ :=
  let i00 := (m / 1) % 2; let i01 := (m / 2) % 2; let i10 := (m / 4) % 2; let i11 := (m / 8) % 2
  let j00 := (m / 16) % 2; let j01 := (m / 32) % 2; let j10 := (m / 64) % 2; let j11 := (m / 128) % 2
  let k00 := (m / 256) % 2; let k01 := (m / 512) % 2; let k10 := (m / 1024) % 2; let k11 := (m / 2048) % 2
  let eCnt : ℤ := i00 + i01 + i10 + i11 + j00 + j01 + j10 + j11 + k00 + k01 + k10 + k11
  let sos : ℤ :=
    etQ4 i00 j00 j10 i10 k00 k10 i01 + etQ4 i01 j01 j11 i11 k00 k10 i00 +
    etQ4 i10 j00 j10 i00 k01 k11 i11 + etQ4 i11 j01 j11 i01 k01 k11 i10 +
    etQ4 j00 i00 i10 j10 k00 k01 j01 + etQ4 j01 i01 i11 j11 k00 k01 j00 +
    etQ4 j10 i00 i10 j00 k10 k11 j11 + etQ4 j11 i01 i11 j01 k10 k11 j10 +
    etQ4 k00 i00 i01 k10 j00 j01 k01 + etQ4 k01 i10 i11 k11 j00 j01 k00 +
    etQ4 k10 i00 i01 k00 j10 j11 k11 + etQ4 k11 i10 i11 k01 j10 j11 k10
  4 * (225000000 * eCnt + sos)

private def isC4FreeQ3 (m : ℕ) : Bool :=
  let i00 := (m / 1) % 2; let i01 := (m / 2) % 2; let i10 := (m / 4) % 2; let i11 := (m / 8) % 2
  let j00 := (m / 16) % 2; let j01 := (m / 32) % 2; let j10 := (m / 64) % 2; let j11 := (m / 128) % 2
  let k00 := (m / 256) % 2; let k01 := (m / 512) % 2; let k10 := (m / 1024) % 2; let k11 := (m / 2048) % 2
  !(i00 == 1 && i10 == 1 && j00 == 1 && j10 == 1) &&
  !(i01 == 1 && i11 == 1 && j01 == 1 && j11 == 1) &&
  !(i00 == 1 && i01 == 1 && k00 == 1 && k10 == 1) &&
  !(i10 == 1 && i11 == 1 && k01 == 1 && k11 == 1) &&
  !(j00 == 1 && j01 == 1 && k00 == 1 && k01 == 1) &&
  !(j10 == 1 && j11 == 1 && k10 == 1 && k11 == 1)

private def br {α : Type} (x d : ℕ) (t e : α) : α :=
  if (x / d) % 2 == 1 then t else e

private structure WData where
  wt : ℤ
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ
  x6 : ℤ
  x7 : ℤ
  x8 : ℤ
  x9 : ℤ
  deriving DecidableEq

private def wZero : WData := ⟨0, 0,0,0,0,0, 0,0,0,0,0⟩

private def wDot (a b : WData) : ℤ :=
  a.wt * (a.x0*b.x0 + a.x1*b.x1 + a.x2*b.x2 + a.x3*b.x3 + a.x4*b.x4 +
          a.x5*b.x5 + a.x6*b.x6 + a.x7*b.x7 + a.x8*b.x8 + a.x9*b.x9)

private def wtQ2 (f : ℕ) : ℤ := match f with
  | 0 => 16 | 1 | 2 | 4 | 8 | 3 | 5 | 10 | 12 | 7 | 11 | 13 | 14 => 4 | 6 | 9 => 8 | _ => 0

private def getW (m : ℕ) : WData := (br m 2048 (br m 1024 (br m 512 (br m 256 (br m 128 (br m 64 wZero (br m 32 (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 1553,0,294,0,0,-4,-20,15,-6,0⟩ ⟨16, 217,0,300,28,0,-12,-3,-6,0,-1⟩))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1553,0,294,0,0,-4,-20,15,-6,0⟩) (br m 1 ⟨8, 0,1115,0,0,0,76,0,-9,0,0⟩ wZero)) (br m 2 (br m 1 wZero ⟨16, -217,0,300,-28,0,-12,-3,6,0,-1⟩) wZero)))) (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 wZero ⟨4, 1553,0,294,0,0,-4,-20,15,-6,0⟩) (br m 1 ⟨4, 1571,179,0,-23,1,2,3,-11,1,8⟩ wZero))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1571,179,0,-23,1,2,3,-11,1,8⟩) (br m 1 ⟨4, 814,0,-1331,-204,0,-29,40,0,99,0⟩ wZero)) wZero)) (br m 8 (br m 4 wZero (br m 2 (br m 1 wZero ⟨16, 0,217,300,0,28,12,-3,0,-6,1⟩) wZero)) wZero)))) (br m 64 (br m 32 (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 (br m 1 wZero ⟨4, 1553,0,294,0,0,-4,-20,15,-6,0⟩) (br m 1 ⟨4, 1571,179,0,-23,1,2,3,-11,1,8⟩ wZero))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1571,179,0,-23,1,2,3,-11,1,8⟩) (br m 1 ⟨4, 814,0,-1331,-204,0,-29,40,0,99,0⟩ wZero)) wZero))) (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 wZero ⟨8, 0,1115,0,0,0,76,0,-9,0,0⟩) (br m 1 ⟨4, 814,0,-1331,-204,0,-29,40,0,99,0⟩ wZero))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 814,0,-1331,-204,0,-29,40,0,99,0⟩) (br m 1 wZero ⟨4, -1485,0,-437,-207,0,91,91,0,133,0⟩)) (br m 2 wZero (br m 1 ⟨4, -1485,0,-437,-207,0,91,91,0,133,0⟩ wZero)))) (br m 8 wZero (br m 4 (br m 2 wZero (br m 1 ⟨4, -1485,0,-437,-207,0,91,91,0,133,0⟩ wZero)) wZero)))) (br m 32 (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 (br m 1 wZero ⟨16, 0,-217,300,0,-28,12,-3,0,6,1⟩) wZero)) wZero)) (br m 16 (br m 8 wZero (br m 4 (br m 2 wZero (br m 1 ⟨4, -1485,0,-437,-207,0,91,91,0,133,0⟩ wZero)) wZero)) wZero)))) (br m 128 (br m 64 wZero (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 1580,19,12,-30,-20,0,-9,-18,-6,-8⟩ ⟨4, 142,1398,-713,78,64,31,33,23,60,29⟩))) (br m 4 (br m 2 (br m 1 ⟨4, -662,1395,95,-36,312,-6,-18,-19,-12,-16⟩ wZero) wZero) (br m 2 wZero (br m 1 wZero ⟨4, -1119,-270,-211,1062,37,4,13,-11,2,1⟩)))) (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨16, 773,155,32,30,12,7,-1,-16,-2,1⟩))) wZero)) (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, 1580,19,-12,-30,-20,0,-9,-18,-6,-8⟩ ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 ⟨4, 1576,-105,0,-61,-9,-8,-15,-7,8,7⟩ wZero))) (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩)) wZero)) (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, 142,1398,-713,78,64,31,33,23,60,29⟩ ⟨16, 155,773,32,12,30,-7,-1,-2,-16,-1⟩) (br m 1 wZero ⟨16, -558,-558,23,-4,-4,0,-1,16,16,0⟩))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) wZero))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -662,1395,95,-36,312,-6,-18,-19,-12,-16⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 wZero ⟨4, 250,-372,342,-30,146,50,41,-1,113,-22⟩) (br m 1 wZero ⟨4, 786,-1086,-756,46,180,-96,2,113,-50,190⟩)) (br m 2 wZero (br m 1 wZero ⟨8, 780,208,593,-496,-1,5,18,11,2,0⟩)))) (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩))) (br m 4 (br m 2 (br m 1 ⟨4, 250,-372,342,-30,146,50,41,-1,113,-22⟩ ⟨4, -1577,-83,0,58,7,-3,8,12,2,-37⟩) (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) wZero))) (br m 16 (br m 8 wZero (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 wZero ⟨4, -1111,1022,259,-134,-254,20,159,25,132,76⟩)) wZero)) (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 (br m 2 (br m 1 ⟨4, 786,-1086,-756,46,180,-96,2,113,-50,190⟩ wZero) (br m 1 ⟨4, -1111,1022,259,-134,-254,20,159,25,132,76⟩ ⟨4, -919,1276,0,-86,60,115,-55,-17,-13,7⟩)) wZero)))) (br m 32 (br m 16 (br m 8 wZero (br m 4 wZero (br m 2 (br m 1 ⟨4, -956,1246,0,10,-177,14,-35,13,6,3⟩ wZero) wZero))) wZero) (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -1119,-270,-211,1062,37,4,13,-11,2,1⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 ⟨8, 780,208,593,-496,-1,5,18,11,2,0⟩ wZero) wZero) wZero))))))) (br m 256 (br m 128 (br m 64 wZero (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, -662,-1395,95,-36,-312,-6,-18,19,-12,16⟩ wZero)) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1580,19,12,-30,-20,0,-9,-18,-6,-8⟩) wZero) (br m 2 (br m 1 wZero ⟨4, 142,-1398,-713,-78,-64,31,33,23,60,-29⟩) (br m 1 wZero ⟨4, -1119,270,-211,-1062,-37,4,13,-11,2,-1⟩)))) (br m 8 wZero (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) (br m 2 (br m 1 wZero ⟨16, -773,155,32,-30,12,7,-1,16,-2,1⟩) wZero)))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 1580,19,-12,-30,-20,0,-9,-18,-6,-8⟩) wZero) (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero)) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1576,-105,0,-61,-9,-8,-15,-7,8,7⟩) wZero) (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)))) (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 142,1398,-713,78,64,31,33,23,60,29⟩) wZero) (br m 2 (br m 1 wZero ⟨16, -155,773,32,-12,30,-7,-1,2,-16,-1⟩) (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 wZero (br m 2 (br m 1 wZero ⟨16, 558,-558,23,4,-4,0,-1,-16,16,0⟩) wZero)))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -662,1395,95,-36,312,-6,-18,-19,-12,-16⟩) wZero) (br m 2 wZero (br m 1 ⟨4, 250,-372,342,-30,146,50,41,-1,113,-22⟩ wZero))) (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 786,-1086,-756,46,180,-96,2,113,-50,190⟩ ⟨8, -780,208,593,496,-1,5,-18,11,2,0⟩)))) (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 250,372,342,-30,-146,50,41,1,113,22⟩ wZero)) (br m 2 wZero (br m 1 ⟨4, -1577,-83,0,58,7,-3,8,12,2,-37⟩ wZero))) (br m 4 (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero)))) (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, -1111,1022,259,-134,-254,20,159,25,132,76⟩ wZero)))) (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 786,1086,-756,46,-180,-96,2,-113,-50,-190⟩ wZero)) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 ⟨4, -1111,-1022,259,-134,254,20,159,-25,132,-76⟩ wZero)) (br m 2 wZero (br m 1 ⟨4, -919,1276,0,-86,60,115,-55,-17,-13,7⟩ wZero)))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, -956,1246,0,10,-177,14,-35,13,6,3⟩)) wZero) wZero) wZero) (br m 16 wZero (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -1119,-270,-211,1062,37,4,13,-11,2,1⟩) (br m 1 ⟨8, 780,208,-593,496,1,5,18,11,2,0⟩ wZero)) wZero) wZero))))) (br m 128 (br m 64 wZero (br m 32 (br m 16 (br m 8 wZero (br m 4 (br m 2 wZero (br m 1 ⟨4, 1465,0,-137,40,0,-207,486,0,-150,0⟩ wZero)) wZero)) wZero) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, -406,0,1320,734,0,119,51,0,35,0⟩ ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, 1302,0,-894,0,0,-18,-17,-61,10,0⟩) wZero)) (br m 4 (br m 2 wZero (br m 1 ⟨4, 1283,0,-452,95,0,-3,131,0,59,0⟩ wZero)) wZero)) (br m 8 (br m 4 (br m 2 (br m 1 ⟨8, 1080,-288,0,0,0,-9,-26,-13,4,0⟩ ⟨4, -494,-1270,793,-84,-71,-8,-11,19,9,40⟩) wZero) (br m 2 (br m 1 ⟨4, -494,-1270,793,-84,-71,-8,-11,19,9,40⟩ ⟨16, 0,790,-16,0,27,-6,0,0,-13,-2⟩) wZero)) (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨16, 0,134,-738,0,-194,-115,68,0,-70,42⟩))))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 wZero ⟨8, 0,1113,15,0,97,-42,0,-3,0,0⟩) wZero)) wZero) (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 653,0,1313,-439,0,-72,-5,0,-22,0⟩ wZero) (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) (br m 2 (br m 1 wZero ⟨4, -82,0,-1573,0,0,105,59,20,-53,0⟩) wZero)) (br m 4 (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) (br m 1 ⟨4, 1519,0,353,82,0,22,-98,0,33,0⟩ wZero)) wZero))) (br m 16 wZero (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 1203,0,578,633,0,-332,-10,0,123,0⟩ wZero) (br m 1 ⟨4, 1312,-44,771,205,-314,39,-119,-15,-5,-46⟩ wZero)) wZero) (br m 4 (br m 2 (br m 1 ⟨4, 1312,44,771,205,314,39,-119,15,-5,46⟩ wZero) (br m 1 ⟨4, 1362,0,6,123,0,-28,-77,0,-51,0⟩ wZero)) (br m 2 wZero (br m 1 wZero ⟨4, -786,0,-1354,0,0,-216,-24,29,-7,0⟩)))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, -1358,0,294,509,0,-544,-3,0,-23,0⟩ wZero) wZero) wZero) wZero) wZero) wZero))))) (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 1580,19,12,-30,-20,0,-9,-18,-6,-8⟩ ⟨4, 142,1398,-713,78,64,31,33,23,60,29⟩))) (br m 4 (br m 2 (br m 1 ⟨4, -662,1395,95,-36,312,-6,-18,-19,-12,-16⟩ wZero) wZero) (br m 2 wZero (br m 1 wZero ⟨4, -1119,-270,-211,1062,37,4,13,-11,2,1⟩))))) (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -662,-1395,95,-36,-312,-6,-18,19,-12,16⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 wZero ⟨4, 250,372,342,-30,-146,50,41,1,113,22⟩) (br m 1 wZero ⟨4, 786,1086,-756,46,-180,-96,2,-113,-50,-190⟩)) (br m 2 wZero (br m 1 wZero ⟨8, 780,208,-593,496,1,5,18,11,2,0⟩)))) (br m 8 wZero (br m 4 wZero (br m 2 (br m 1 ⟨4, -956,1246,0,10,-177,14,-35,13,6,3⟩ wZero) wZero))))) (br m 32 (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨16, 773,-155,32,30,-12,7,-1,-16,2,1⟩))) wZero)) (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩))) (br m 4 (br m 2 (br m 1 ⟨4, 250,-372,342,-30,146,50,41,-1,113,-22⟩ ⟨4, -1577,-83,0,58,7,-3,8,12,2,-37⟩) (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) wZero)) wZero))) (br m 64 (br m 32 (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, 1580,19,-12,-30,-20,0,-9,-18,-6,-8⟩ ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 ⟨4, 1576,-105,0,-61,-9,-8,-15,-7,8,7⟩ wZero))) (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩)) wZero))) (br m 16 (br m 8 wZero (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 wZero ⟨4, -1111,-1022,259,-134,254,20,159,-25,132,-76⟩)) wZero)) wZero)) (br m 32 (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, 142,-1398,-713,-78,-64,31,33,23,60,-29⟩ ⟨16, 155,-773,32,12,-30,-7,-1,-2,16,-1⟩) (br m 1 wZero ⟨16, -558,558,23,-4,4,0,-1,16,-16,0⟩))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) wZero))) (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 (br m 2 (br m 1 ⟨4, 786,-1086,-756,46,180,-96,2,113,-50,190⟩ wZero) (br m 1 ⟨4, -1111,1022,259,-134,-254,20,159,25,132,76⟩ ⟨4, -919,1276,0,-86,60,115,-55,-17,-13,7⟩)) wZero)) (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -1119,270,-211,-1062,-37,4,13,-11,2,-1⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 ⟨8, -780,208,593,496,-1,5,-18,11,2,0⟩ wZero) wZero) wZero)))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, -406,0,1320,734,0,119,51,0,35,0⟩ ⟨8, 1080,-288,0,0,0,-9,-26,-13,4,0⟩))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 653,0,1313,-439,0,-72,-5,0,-22,0⟩) (br m 1 wZero ⟨4, 1203,0,578,633,0,-332,-10,0,123,0⟩)) (br m 2 (br m 1 ⟨4, -1358,0,294,509,0,-544,-3,0,-23,0⟩ wZero) wZero))) (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, -494,-1270,793,-84,-71,-8,-11,19,9,40⟩))) wZero)) (br m 16 (br m 8 wZero (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 wZero ⟨4, 1312,-44,771,205,-314,39,-119,-15,-5,-46⟩)) wZero)) wZero)) (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, -494,-1270,793,-84,-71,-8,-11,19,9,40⟩))) wZero) (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 1302,0,-894,0,0,-18,-17,-61,10,0⟩ ⟨16, 790,0,-16,27,0,6,0,-13,0,2⟩))) (br m 4 (br m 2 (br m 1 ⟨8, 0,1113,15,0,97,-42,0,-3,0,0⟩ ⟨4, -82,0,-1573,0,0,105,59,20,-53,0⟩) wZero) wZero))) wZero)) (br m 64 (br m 32 (br m 16 (br m 8 wZero (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 wZero ⟨4, 1312,44,771,205,314,39,-119,15,-5,46⟩)) wZero)) wZero) (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, 1465,0,-137,40,0,-207,486,0,-150,0⟩ wZero) (br m 1 ⟨4, 1283,0,-452,95,0,-3,131,0,59,0⟩ wZero))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1519,0,353,82,0,22,-98,0,33,0⟩) (br m 1 wZero ⟨4, 1362,0,6,123,0,-28,-77,0,-51,0⟩)) wZero)) wZero)) (br m 32 wZero (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨16, 134,0,-738,-194,0,115,68,-70,0,-42⟩))) (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, -786,0,-1354,0,0,-216,-24,29,-7,0⟩)) wZero))))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 725,-1218,463,119,-471,-39,-28,-29,-67,-77⟩)) (br m 2 wZero (br m 1 ⟨4, -210,106,-1055,-126,51,-39,-25,66,-52,-12⟩ wZero))) (br m 4 (br m 2 (br m 1 wZero ⟨4, -210,-106,-1055,-126,-51,-39,-25,-66,-52,12⟩) wZero) (br m 2 (br m 1 ⟨4, 725,1218,463,119,471,-39,-28,29,-67,77⟩ wZero) wZero))) (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, -314,-415,790,41,457,41,55,2,65,-6⟩ ⟨4, 0,0,0,0,0,0,0,0,0,0⟩)) (br m 2 wZero (br m 1 ⟨4, -1572,-124,-92,42,24,-1,-3,18,15,9⟩ wZero))) (br m 4 wZero (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero)))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -314,-415,790,41,457,41,55,2,65,-6⟩) (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩)) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, -915,-931,-141,3,865,-28,2,-79,-96,-29⟩) wZero) (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)))) (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 725,-1218,463,119,-471,-39,-28,-29,-67,-77⟩ ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, -208,1566,0,11,19,-28,17,-4,-18,-49⟩)) wZero) (br m 4 wZero (br m 2 (br m 1 ⟨4, -83,1573,0,-42,46,-96,-53,28,-17,25⟩ wZero) wZero))))) (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩))) (br m 4 (br m 2 (br m 1 ⟨4, -314,415,790,41,-457,41,55,-2,65,6⟩ ⟨4, -1572,-124,-92,42,24,-1,-3,18,15,9⟩) wZero) (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) wZero))) wZero) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, -210,106,-1055,-126,51,-39,-25,66,-52,-12⟩ ⟨4, -1572,-124,92,42,24,-1,-3,18,15,9⟩) wZero) (br m 2 wZero (br m 1 ⟨4, -1414,706,0,38,12,10,36,5,13,7⟩ ⟨4, -1534,33,377,6,-18,1,30,21,-5,-1⟩))) (br m 4 (br m 2 (br m 1 ⟨4, -915,931,-141,3,-865,-28,2,79,-96,29⟩ wZero) wZero) (br m 2 wZero (br m 1 ⟨4, -1125,-335,-1025,-267,-9,-16,15,-2,5,-5⟩ wZero)))) (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) (br m 1 ⟨4, -1534,33,377,6,-18,1,30,21,-5,-1⟩ wZero))) wZero)))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -314,415,790,41,-457,41,55,-2,65,6⟩ wZero) (br m 1 ⟨4, -915,931,-141,3,-865,-28,2,79,-96,29⟩ wZero))) (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩)) (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) wZero))) (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, -210,-106,-1055,-126,-51,-39,-25,-66,-52,12⟩ wZero) (br m 1 ⟨4, -915,-931,-141,3,865,-28,2,-79,-96,-29⟩ wZero)) (br m 2 (br m 1 ⟨4, -1572,-124,92,42,24,-1,-3,18,15,9⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 wZero ⟨4, -1414,706,0,38,12,10,36,5,13,7⟩) (br m 1 wZero ⟨4, -1125,-335,-1025,-267,-9,-16,15,-2,5,-5⟩)) (br m 2 (br m 1 wZero ⟨4, -1534,-33,377,-6,18,1,30,21,-5,1⟩) wZero)))) (br m 16 wZero (br m 8 wZero (br m 4 (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, -1125,-335,1025,-267,-9,-16,15,-2,5,-5⟩) wZero) wZero)))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 725,1218,463,119,471,-39,-28,29,-67,77⟩ wZero) (br m 1 wZero ⟨4, -83,1573,0,-42,46,-96,-53,28,-17,25⟩)) (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) wZero) (br m 2 (br m 1 ⟨4, -208,1566,0,11,19,-28,17,-4,-18,-49⟩ wZero) wZero))) (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, -1534,-33,377,-6,18,1,30,21,-5,1⟩) wZero) wZero))) (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) (br m 2 wZero (br m 1 ⟨4, -1125,-335,1025,-267,-9,-16,15,-2,5,-5⟩ wZero))) wZero) wZero)))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 1394,463,-222,-238,224,218,22,338,-30,-115⟩)) wZero) wZero) (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, -316,334,-972,1105,161,206,23,-147,0,-94⟩ ⟨4, -479,-1050,-4,4,-7,-1,-54,11,-28,-10⟩)) (br m 2 wZero (br m 1 wZero ⟨4, -1210,-1011,66,-52,-52,-19,30,-55,8,-10⟩))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) wZero))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -316,334,-972,1105,161,206,23,-147,0,-94⟩) (br m 1 wZero ⟨4, 800,-159,89,-42,-23,5,29,24,47,-3⟩)) (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 441,1467,298,110,173,22,-43,-45,-15,70⟩)) wZero)) (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 1394,463,-222,-238,224,218,22,338,-30,-115⟩ ⟨4, -479,-1050,4,4,-7,-1,-54,11,-28,-10⟩) (br m 1 ⟨4, 800,-159,89,-42,-23,5,29,24,47,-3⟩ ⟨4, -599,-1463,0,13,-13,2,-20,20,-5,2⟩)) wZero) (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨4, -1220,284,-550,67,-781,74,-88,0,6,-1⟩)))))) (br m 32 wZero (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) (br m 2 wZero (br m 1 ⟨4, -1555,-253,0,60,5,-48,-59,-80,24,-3⟩ wZero))) wZero) (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -1210,-1011,66,-52,-52,-19,30,-55,8,-10⟩) wZero) wZero) wZero)))) (br m 64 (br m 32 (br m 16 wZero (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, -1576,-58,0,38,-29,-10,66,-39,-51,25⟩) wZero) wZero))) (br m 16 wZero (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 441,1467,298,110,173,22,-43,-45,-15,70⟩ wZero)) wZero) wZero))) (br m 32 wZero (br m 16 wZero (br m 8 (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, -1220,284,-550,67,-781,74,-88,0,6,-1⟩)) wZero) wZero)))))))) (br m 1024 (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 wZero (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, -662,-1395,95,-36,-312,-6,-18,19,-12,16⟩ wZero)) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1580,19,12,-30,-20,0,-9,-18,-6,-8⟩) wZero) (br m 2 (br m 1 wZero ⟨4, 142,-1398,-713,-78,-64,31,33,23,60,-29⟩) (br m 1 wZero ⟨4, -1119,270,-211,-1062,-37,4,13,-11,2,-1⟩))))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -662,-1395,95,-36,-312,-6,-18,19,-12,16⟩) wZero) (br m 2 wZero (br m 1 ⟨4, 250,372,342,-30,-146,50,41,1,113,22⟩ wZero))) (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 786,1086,-756,46,-180,-96,2,-113,-50,-190⟩ ⟨8, -780,208,-593,-496,1,5,-18,11,2,0⟩)))) (br m 8 (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, -956,1246,0,10,-177,14,-35,13,6,3⟩)) wZero) wZero))) (br m 32 (br m 16 wZero (br m 8 wZero (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) (br m 2 (br m 1 wZero ⟨16, -773,-155,32,-30,-12,7,-1,16,2,1⟩) wZero)))) (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 250,372,342,-30,-146,50,41,1,113,22⟩ wZero)) (br m 2 wZero (br m 1 ⟨4, -1577,-83,0,58,7,-3,8,12,2,-37⟩ wZero))) (br m 4 (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero))) wZero))) (br m 64 (br m 32 (br m 16 wZero (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 1580,19,-12,-30,-20,0,-9,-18,-6,-8⟩) wZero) (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero)) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1576,-105,0,-61,-9,-8,-15,-7,8,7⟩) wZero) (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))))) (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, -1111,-1022,259,-134,254,20,159,-25,132,-76⟩ wZero)))) wZero)) (br m 32 (br m 16 wZero (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 142,-1398,-713,-78,-64,31,33,23,60,-29⟩) wZero) (br m 2 (br m 1 wZero ⟨16, -155,-773,32,-12,-30,-7,-1,2,16,-1⟩) (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 wZero (br m 2 (br m 1 wZero ⟨16, 558,558,23,4,4,0,-1,-16,-16,0⟩) wZero)))) (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 786,1086,-756,46,-180,-96,2,-113,-50,-190⟩ wZero)) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 ⟨4, -1111,-1022,259,-134,254,20,159,-25,132,-76⟩ wZero)) (br m 2 wZero (br m 1 ⟨4, -919,1276,0,-86,60,115,-55,-17,-13,7⟩ wZero)))) (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -1119,270,-211,-1062,-37,4,13,-11,2,-1⟩) (br m 1 ⟨8, -780,208,-593,-496,1,5,-18,11,2,0⟩ wZero)) wZero) wZero))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 725,1218,463,119,471,-39,-28,29,-67,77⟩)) (br m 2 wZero (br m 1 ⟨4, -210,-106,-1055,-126,-51,-39,-25,-66,-52,12⟩ wZero))) (br m 4 (br m 2 (br m 1 wZero ⟨4, -210,106,-1055,-126,51,-39,-25,66,-52,-12⟩) wZero) (br m 2 (br m 1 ⟨4, 725,-1218,463,119,-471,-39,-28,-29,-67,-77⟩ wZero) wZero))) (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩))) (br m 4 (br m 2 (br m 1 ⟨4, -314,415,790,41,-457,41,55,-2,65,6⟩ ⟨4, -1572,-124,-92,42,24,-1,-3,18,15,9⟩) wZero) (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) wZero)))) (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -314,-415,790,41,457,41,55,2,65,-6⟩ wZero) (br m 1 ⟨4, -915,-931,-141,3,865,-28,2,-79,-96,-29⟩ wZero))) (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩)) (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) wZero))) (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 725,1218,463,119,471,-39,-28,29,-67,77⟩ wZero) (br m 1 wZero ⟨4, -83,1573,0,-42,46,-96,-53,28,-17,25⟩)) (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) wZero) (br m 2 (br m 1 ⟨4, -208,1566,0,11,19,-28,17,-4,-18,-49⟩ wZero) wZero))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, -314,-415,790,41,457,41,55,2,65,-6⟩ ⟨4, 0,0,0,0,0,0,0,0,0,0⟩)) (br m 2 wZero (br m 1 ⟨4, -1572,-124,-92,42,24,-1,-3,18,15,9⟩ wZero))) (br m 4 wZero (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero))) wZero) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, -210,-106,-1055,-126,-51,-39,-25,-66,-52,12⟩ wZero) (br m 1 ⟨4, -915,-931,-141,3,865,-28,2,-79,-96,-29⟩ wZero)) (br m 2 (br m 1 ⟨4, -1572,-124,92,42,24,-1,-3,18,15,9⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 wZero ⟨4, -1414,706,0,38,12,10,36,5,13,7⟩) (br m 1 wZero ⟨4, -1125,-335,-1025,-267,-9,-16,15,-2,5,-5⟩)) (br m 2 (br m 1 wZero ⟨4, -1534,-33,377,-6,18,1,30,21,-5,1⟩) wZero))) (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, -1534,33,377,6,-18,1,30,21,-5,-1⟩) wZero) wZero))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -314,415,790,41,-457,41,55,-2,65,6⟩) (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩)) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, -915,931,-141,3,-865,-28,2,79,-96,29⟩) wZero) (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)))) (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, -210,106,-1055,-126,51,-39,-25,66,-52,-12⟩ ⟨4, -1572,-124,92,42,24,-1,-3,18,15,9⟩) wZero) (br m 2 wZero (br m 1 ⟨4, -1414,706,0,38,12,10,36,5,13,7⟩ ⟨4, -1534,33,377,6,-18,1,30,21,-5,-1⟩))) (br m 4 (br m 2 (br m 1 ⟨4, -915,931,-141,3,-865,-28,2,79,-96,29⟩ wZero) wZero) (br m 2 wZero (br m 1 ⟨4, -1125,-335,-1025,-267,-9,-16,15,-2,5,-5⟩ wZero))))) (br m 16 wZero (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) (br m 2 wZero (br m 1 ⟨4, -1125,-335,1025,-267,-9,-16,15,-2,5,-5⟩ wZero))) wZero))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 725,-1218,463,119,-471,-39,-28,-29,-67,-77⟩ ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, -208,1566,0,11,19,-28,17,-4,-18,-49⟩)) wZero) (br m 4 wZero (br m 2 (br m 1 ⟨4, -83,1573,0,-42,46,-96,-53,28,-17,25⟩ wZero) wZero))) (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) (br m 1 ⟨4, -1534,-33,377,-6,18,1,30,21,-5,1⟩ wZero))) wZero)) (br m 16 (br m 8 wZero (br m 4 (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, -1125,-335,1025,-267,-9,-16,15,-2,5,-5⟩) wZero) wZero)) wZero))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, -1358,0,294,509,0,-544,-3,0,-23,0⟩)) (br m 2 wZero (br m 1 ⟨4, 653,0,1313,-439,0,-72,-5,0,-22,0⟩ wZero))) (br m 4 (br m 2 (br m 1 wZero ⟨4, -406,0,1320,734,0,119,51,0,35,0⟩) wZero) (br m 2 (br m 1 wZero ⟨8, -1080,-288,0,0,0,-9,26,-13,4,0⟩) (br m 1 ⟨4, 1203,0,578,633,0,-332,-10,0,123,0⟩ wZero)))) (br m 8 wZero (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) (br m 2 (br m 1 wZero ⟨4, -494,1270,793,84,71,-8,-11,19,9,-40⟩) wZero)))) (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 1312,-44,771,205,-314,39,-119,-15,-5,-46⟩ wZero)))) wZero)) (br m 32 (br m 16 (br m 8 wZero (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) (br m 2 (br m 1 wZero ⟨4, -494,1270,793,84,71,-8,-11,19,9,-40⟩) wZero))) (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨8, 0,1113,-15,0,-97,-42,0,-3,0,0⟩ wZero)) (br m 2 wZero (br m 1 ⟨4, -82,0,-1573,0,0,105,59,20,-53,0⟩ wZero))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1302,0,-894,0,0,-18,-17,-61,10,0⟩) wZero) (br m 2 (br m 1 wZero ⟨16, -790,0,-16,-27,0,6,0,13,0,2⟩) wZero)))) wZero)) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 1312,44,771,205,314,39,-119,15,-5,46⟩ wZero)))) wZero) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 1465,0,-137,40,0,-207,486,0,-150,0⟩) wZero) (br m 2 wZero (br m 1 ⟨4, 1519,0,353,82,0,22,-98,0,33,0⟩ wZero))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 1283,0,-452,95,0,-3,131,0,59,0⟩) wZero) (br m 2 wZero (br m 1 ⟨4, 1362,0,6,123,0,-28,-77,0,-51,0⟩ wZero)))) wZero)) (br m 32 wZero (br m 16 wZero (br m 8 wZero (br m 4 wZero (br m 2 (br m 1 wZero ⟨16, -134,0,-738,194,0,115,68,70,0,-42⟩) (br m 1 ⟨4, -786,0,-1354,0,0,-216,-24,29,-7,0⟩ wZero)))))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 wZero (br m 4 wZero (br m 2 (br m 1 ⟨4, 1394,463,-222,-238,224,218,22,338,-30,-115⟩ wZero) wZero))) (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 (br m 2 (br m 1 ⟨4, -316,-334,-972,1105,-161,206,23,147,0,94⟩ wZero) wZero) (br m 2 (br m 1 ⟨4, -479,-1050,-4,4,-7,-1,-54,11,-28,-10⟩ ⟨4, -1210,1011,66,52,52,-19,30,-55,8,10⟩) wZero)))) (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -316,334,-972,1105,161,206,23,-147,0,-94⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) (br m 2 (br m 1 ⟨4, 800,-159,89,-42,-23,5,29,24,47,-3⟩ wZero) (br m 1 ⟨4, 441,1467,298,110,173,22,-43,-45,-15,70⟩ wZero)))) (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 1394,-463,-222,-238,-224,218,22,-338,-30,115⟩ wZero) wZero) (br m 2 (br m 1 ⟨4, -479,-1050,4,4,-7,-1,-54,11,-28,-10⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 ⟨4, 800,159,89,-42,23,5,29,-24,47,3⟩ wZero) wZero) (br m 2 (br m 1 ⟨4, -599,-1463,0,13,-13,2,-20,20,-5,2⟩ wZero) (br m 1 wZero ⟨4, -1220,-284,-550,-67,781,74,-88,0,6,1⟩)))))) (br m 32 wZero (br m 16 (br m 8 wZero (br m 4 (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, -1555,-253,0,60,5,-48,-59,-80,24,-3⟩) wZero) wZero)) (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -1210,-1011,66,-52,-52,-19,30,-55,8,-10⟩ wZero) wZero)) wZero)))) (br m 64 (br m 32 (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) (br m 1 ⟨4, -1576,-58,0,38,-29,-10,66,-39,-51,25⟩ wZero))) wZero)) (br m 16 wZero (br m 8 wZero (br m 4 (br m 2 (br m 1 ⟨4, 441,-1467,298,110,-173,22,-43,45,-15,-70⟩ wZero) wZero) wZero)))) (br m 32 wZero (br m 16 wZero (br m 8 wZero (br m 4 wZero (br m 2 (br m 1 ⟨4, -1220,284,-550,67,-781,74,-88,0,6,-1⟩ wZero) wZero))))))))) (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 wZero (br m 8 wZero (br m 4 (br m 2 wZero (br m 1 ⟨4, 1465,0,-137,40,0,-207,486,0,-150,0⟩ wZero)) wZero))) (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 wZero ⟨8, 0,1113,-15,0,-97,-42,0,-3,0,0⟩) wZero)) wZero) (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, -1358,0,294,509,0,-544,-3,0,-23,0⟩ wZero) wZero) wZero) wZero))) (br m 32 wZero (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 653,0,1313,-439,0,-72,-5,0,-22,0⟩ wZero) (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) (br m 2 (br m 1 wZero ⟨4, -82,0,-1573,0,0,105,59,20,-53,0⟩) wZero)) (br m 4 (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) (br m 1 ⟨4, 1519,0,353,82,0,22,-98,0,33,0⟩ wZero)) wZero)) wZero))) (br m 64 (br m 32 (br m 16 wZero (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, -406,0,1320,734,0,119,51,0,35,0⟩ ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, 1302,0,-894,0,0,-18,-17,-61,10,0⟩) wZero)) (br m 4 (br m 2 wZero (br m 1 ⟨4, 1283,0,-452,95,0,-3,131,0,59,0⟩ wZero)) wZero))) wZero) (br m 32 (br m 16 wZero (br m 8 (br m 4 (br m 2 (br m 1 ⟨8, -1080,-288,0,0,0,-9,26,-13,4,0⟩ ⟨4, -494,1270,793,84,71,-8,-11,19,9,-40⟩) wZero) (br m 2 (br m 1 ⟨4, -494,1270,793,84,71,-8,-11,19,9,-40⟩ ⟨16, 0,-790,-16,0,-27,-6,0,0,13,-2⟩) wZero)) (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨16, 0,-134,-738,0,194,-115,68,0,70,42⟩))))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 1203,0,578,633,0,-332,-10,0,123,0⟩ wZero) (br m 1 ⟨4, 1312,-44,771,205,-314,39,-119,-15,-5,-46⟩ wZero)) wZero) (br m 4 (br m 2 (br m 1 ⟨4, 1312,44,771,205,314,39,-119,15,-5,46⟩ wZero) (br m 1 ⟨4, 1362,0,6,123,0,-28,-77,0,-51,0⟩ wZero)) (br m 2 wZero (br m 1 wZero ⟨4, -786,0,-1354,0,0,-216,-24,29,-7,0⟩)))) wZero)))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 1394,-463,-222,-238,-224,218,22,-338,-30,115⟩)) wZero) wZero) wZero) wZero) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, -316,334,-972,1105,161,206,23,-147,0,-94⟩ ⟨4, -479,-1050,-4,4,-7,-1,-54,11,-28,-10⟩)) (br m 2 wZero (br m 1 wZero ⟨4, -1210,-1011,66,-52,-52,-19,30,-55,8,-10⟩))) (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) wZero)) wZero) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) wZero) (br m 4 (br m 2 (br m 1 wZero ⟨4, -1576,-58,0,38,-29,-10,66,-39,-51,25⟩) wZero) wZero)) wZero))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -316,-334,-972,1105,-161,206,23,147,0,94⟩) (br m 1 wZero ⟨4, 800,159,89,-42,23,5,29,-24,47,3⟩)) (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, 441,-1467,298,110,-173,22,-43,45,-15,-70⟩)) wZero)) (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero)) (br m 2 wZero (br m 1 ⟨4, -1555,-253,0,60,5,-48,-59,-80,24,-3⟩ wZero))) wZero)) wZero) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 1394,463,-222,-238,224,218,22,338,-30,-115⟩ ⟨4, -479,-1050,4,4,-7,-1,-54,11,-28,-10⟩) (br m 1 ⟨4, 800,-159,89,-42,-23,5,29,24,47,-3⟩ ⟨4, -599,-1463,0,13,-13,2,-20,20,-5,2⟩)) wZero) (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨4, -1220,284,-550,67,-781,74,-88,0,6,-1⟩)))) (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, -1210,1011,66,52,52,-19,30,-55,8,10⟩) wZero) wZero) wZero)) (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 441,1467,298,110,173,22,-43,-45,-15,70⟩ wZero)) wZero) wZero) (br m 8 (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, -1220,-284,-550,-67,781,74,-88,0,6,1⟩)) wZero) wZero)))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 wZero (br m 4 wZero (br m 2 (br m 1 ⟨4, 1394,-463,-222,-238,-224,218,22,-338,-30,115⟩ wZero) wZero))) wZero) wZero) (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero))) (br m 4 (br m 2 (br m 1 ⟨4, -316,-334,-972,1105,-161,206,23,147,0,94⟩ wZero) wZero) (br m 2 (br m 1 ⟨4, -479,-1050,-4,4,-7,-1,-54,11,-28,-10⟩ ⟨4, -1210,1011,66,52,52,-19,30,-55,8,10⟩) wZero))) wZero) (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ wZero) (br m 1 ⟨4, -1576,-58,0,38,-29,-10,66,-39,-51,25⟩ wZero))) wZero) wZero))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -316,-334,-972,1105,-161,206,23,147,0,94⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 wZero ⟨4, 0,0,0,0,0,0,0,0,0,0⟩) wZero) (br m 2 (br m 1 ⟨4, 800,159,89,-42,23,5,29,-24,47,3⟩ wZero) (br m 1 ⟨4, 441,-1467,298,110,-173,22,-43,45,-15,-70⟩ wZero)))) (br m 8 wZero (br m 4 (br m 2 (br m 1 ⟨4, 0,0,0,0,0,0,0,0,0,0⟩ ⟨4, -1555,-253,0,60,5,-48,-59,-80,24,-3⟩) wZero) wZero))) wZero) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 ⟨4, 1394,-463,-222,-238,-224,218,22,-338,-30,115⟩ wZero) wZero) (br m 2 (br m 1 ⟨4, -479,-1050,4,4,-7,-1,-54,11,-28,-10⟩ wZero) wZero)) (br m 4 (br m 2 (br m 1 ⟨4, 800,159,89,-42,23,5,29,-24,47,3⟩ wZero) wZero) (br m 2 (br m 1 ⟨4, -599,-1463,0,13,-13,2,-20,20,-5,2⟩ wZero) (br m 1 wZero ⟨4, -1220,-284,-550,-67,781,74,-88,0,6,1⟩)))) (br m 8 (br m 4 wZero (br m 2 (br m 1 ⟨4, -1210,1011,66,52,52,-19,30,-55,8,10⟩ wZero) wZero)) wZero)) (br m 16 (br m 8 wZero (br m 4 (br m 2 (br m 1 ⟨4, 441,-1467,298,110,-173,22,-43,45,-15,-70⟩ wZero) wZero) wZero)) (br m 8 wZero (br m 4 wZero (br m 2 (br m 1 ⟨4, -1220,-284,-550,-67,781,74,-88,0,6,1⟩ wZero) wZero))))))) (br m 128 (br m 64 (br m 32 (br m 16 wZero (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 1443,552,-215,64,109,-7,98,-56,96,-2⟩ wZero)) wZero) (br m 4 (br m 2 (br m 1 ⟨4, 1443,-552,-215,64,-109,-7,98,56,96,2⟩ wZero) wZero) wZero))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 1443,552,-215,64,109,-7,98,-56,96,-2⟩) wZero) (br m 2 (br m 1 ⟨4, 1443,552,-215,64,109,-7,98,-56,96,-2⟩ wZero) wZero)) wZero) wZero)) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 wZero (br m 1 ⟨4, 1443,552,-215,64,109,-7,98,-56,96,-2⟩ wZero)) wZero) (br m 4 (br m 2 (br m 1 ⟨4, 1443,-552,-215,64,-109,-7,98,56,96,2⟩ wZero) wZero) wZero)) (br m 8 (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨16, 542,0,-538,-103,0,69,-95,117,0,69⟩))) (br m 4 wZero (br m 2 (br m 1 wZero ⟨16, -542,0,-538,103,0,69,-95,-117,0,69⟩) wZero)))) (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 (br m 1 wZero ⟨16, 0,542,-538,0,-103,-69,-95,0,117,-69⟩) wZero)) wZero)))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 wZero ⟨4, 1443,-552,-215,64,-109,-7,98,56,96,2⟩) wZero) (br m 2 (br m 1 ⟨4, 1443,-552,-215,64,-109,-7,98,56,96,2⟩ wZero) wZero)) wZero) wZero) (br m 16 (br m 8 wZero (br m 4 (br m 2 wZero (br m 1 wZero ⟨4, -676,0,1347,126,0,270,211,0,-190,0⟩)) (br m 2 wZero (br m 1 ⟨4, -676,0,1347,126,0,270,211,0,-190,0⟩ wZero)))) (br m 8 wZero (br m 4 (br m 2 wZero (br m 1 ⟨4, -676,0,1347,126,0,270,211,0,-190,0⟩ wZero)) wZero)))) (br m 32 (br m 16 wZero (br m 8 (br m 4 wZero (br m 2 (br m 1 wZero ⟨16, 0,-542,-538,0,103,-69,-95,0,-117,-69⟩) wZero)) wZero)) (br m 16 (br m 8 wZero (br m 4 (br m 2 wZero (br m 1 ⟨4, -676,0,1347,126,0,270,211,0,-190,0⟩ wZero)) wZero)) (br m 8 wZero (br m 4 wZero (br m 2 wZero (br m 1 wZero ⟨16, 0,0,-788,0,0,0,0,0,0,0⟩))))))))))))
private def getScoreQ3 (m : ℕ) : ℤ := (br m 2048 (br m 1024 (br m 512 (br m 256 (br m 128 (br m 64 0 (br m 32 (br m 16 0 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6541230868 6552753648))) (br m 4 (br m 2 (br m 1 0 6541230868) (br m 1 6497156240 0)) (br m 2 (br m 1 0 6552753648) 0)))) (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 0 6541230868) (br m 1 6563955920 0))) (br m 4 (br m 2 (br m 1 0 6563955920) (br m 1 6541230868 0)) 0)) (br m 8 (br m 4 0 (br m 2 (br m 1 0 6552753648) 0)) 0)))) (br m 64 (br m 32 (br m 16 0 (br m 8 (br m 4 0 (br m 2 (br m 1 0 6541230868) (br m 1 6563955920 0))) (br m 4 (br m 2 (br m 1 0 6563955920) (br m 1 6541230868 0)) 0))) (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 0 6497156240) (br m 1 6541230868 0))) (br m 4 (br m 2 (br m 1 0 6541230868) (br m 1 0 6552753648)) (br m 2 0 (br m 1 6552753648 0)))) (br m 8 0 (br m 4 (br m 2 0 (br m 1 6552753648 0)) 0)))) (br m 32 (br m 16 0 (br m 8 (br m 4 0 (br m 2 (br m 1 0 6552753648) 0)) 0)) (br m 16 (br m 8 0 (br m 4 (br m 2 0 (br m 1 6552753648 0)) 0)) 0)))) (br m 128 (br m 64 0 (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6563867676 6498971092))) (br m 4 (br m 2 (br m 1 6563669928 0) 0) (br m 2 0 (br m 1 0 6538765320)))) (br m 8 (br m 4 0 (br m 2 0 (br m 1 6365472588 6552715100))) 0)) (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 6563867676 6365472588) (br m 1 6540205292 0))) (br m 4 (br m 2 0 (br m 1 0 6341933096)) 0)) (br m 8 (br m 4 0 (br m 2 (br m 1 6498971092 6552715100) (br m 1 0 6561014492))) (br m 4 (br m 2 (br m 1 0 6341933096) 0) 0))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 6563669928 0) 0)) (br m 4 (br m 2 (br m 1 0 6563867676) (br m 1 0 6498971092)) (br m 2 0 (br m 1 0 6538765320)))) (br m 8 (br m 4 0 (br m 2 0 (br m 1 0 6341933096))) (br m 4 (br m 2 (br m 1 6563867676 6540205292) (br m 1 6365472588 0)) 0))) (br m 16 (br m 8 0 (br m 4 (br m 2 (br m 1 0 6365472588) (br m 1 0 6552715100)) 0)) (br m 8 (br m 4 0 (br m 2 0 (br m 1 6341933096 0))) (br m 4 (br m 2 (br m 1 6498971092 0) (br m 1 6552715100 6561014492)) 0)))) (br m 32 (br m 16 (br m 8 0 (br m 4 0 (br m 2 (br m 1 6472943160 0) 0))) 0) (br m 16 0 (br m 8 (br m 4 0 (br m 2 (br m 1 6538765320 0) 0)) (br m 4 (br m 2 (br m 1 6538765320 0) 0) 0))))))) (br m 256 (br m 128 (br m 64 0 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 6563669928 0)) 0) (br m 4 (br m 2 (br m 1 0 6563867676) 0) (br m 2 (br m 1 0 6498971092) (br m 1 0 6538765320)))) (br m 8 0 (br m 4 (br m 2 (br m 1 0 6365472588) 0) (br m 2 (br m 1 0 6552715100) 0)))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6563867676) 0) (br m 2 (br m 1 0 6365472588) 0)) (br m 4 (br m 2 (br m 1 0 6540205292) 0) (br m 2 0 (br m 1 6341933096 0)))) (br m 8 (br m 4 (br m 2 (br m 1 0 6498971092) 0) (br m 2 (br m 1 0 6552715100) (br m 1 6341933096 0))) (br m 4 0 (br m 2 (br m 1 0 6561014492) 0)))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6563669928) 0) (br m 2 0 (br m 1 6563867676 0))) (br m 4 0 (br m 2 0 (br m 1 6498971092 6538765320)))) (br m 8 (br m 4 (br m 2 0 (br m 1 6563867676 0)) (br m 2 0 (br m 1 6540205292 0))) (br m 4 (br m 2 0 (br m 1 6365472588 0)) (br m 2 (br m 1 0 6341933096) 0)))) (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6365472588 0))) (br m 4 0 (br m 2 0 (br m 1 6552715100 0)))) (br m 8 (br m 4 (br m 2 0 (br m 1 6498971092 0)) 0) (br m 4 (br m 2 (br m 1 0 6341933096) (br m 1 6552715100 0)) (br m 2 0 (br m 1 6561014492 0)))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 0 6472943160)) 0) 0) 0) (br m 16 0 (br m 8 (br m 4 (br m 2 (br m 1 0 6538765320) (br m 1 6538765320 0)) 0) 0))))) (br m 128 (br m 64 0 (br m 32 (br m 16 (br m 8 0 (br m 4 (br m 2 0 (br m 1 6472943160 0)) 0)) 0) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6541230868 6365472588) 0) (br m 2 (br m 1 6365472588 6555193300) 0)) (br m 4 (br m 2 0 (br m 1 6472144972 0)) 0)) (br m 8 (br m 4 (br m 2 (br m 1 6552753648 6552715100) 0) (br m 2 (br m 1 6552715100 6542011064) 0)) (br m 4 0 (br m 2 0 (br m 1 0 6515767900))))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 0 6472943160) 0)) 0) (br m 8 (br m 4 (br m 2 (br m 1 6541230868 0) (br m 1 6365472588 0)) (br m 2 (br m 1 0 6472144972) 0)) (br m 4 (br m 2 (br m 1 6365472588 0) (br m 1 6555193300 0)) 0))) (br m 16 0 (br m 8 (br m 4 (br m 2 (br m 1 6552753648 0) (br m 1 6552715100 0)) 0) (br m 4 (br m 2 (br m 1 6552715100 0) (br m 1 6542011064 0)) (br m 2 0 (br m 1 0 6515767900)))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6497156240 0) 0) 0) 0) 0) 0))))) (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 0 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6563867676 6498971092))) (br m 4 (br m 2 (br m 1 6563669928 0) 0) (br m 2 0 (br m 1 0 6538765320))))) (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 6563669928 0) 0)) (br m 4 (br m 2 (br m 1 0 6563867676) (br m 1 0 6498971092)) (br m 2 0 (br m 1 0 6538765320)))) (br m 8 0 (br m 4 0 (br m 2 (br m 1 6472943160 0) 0))))) (br m 32 (br m 16 0 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6365472588 6552715100))) 0)) (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 0 6341933096))) (br m 4 (br m 2 (br m 1 6563867676 6540205292) (br m 1 6365472588 0)) 0)) 0))) (br m 64 (br m 32 (br m 16 0 (br m 8 (br m 4 0 (br m 2 (br m 1 6563867676 6365472588) (br m 1 6540205292 0))) (br m 4 (br m 2 0 (br m 1 0 6341933096)) 0))) (br m 16 (br m 8 0 (br m 4 (br m 2 (br m 1 0 6365472588) (br m 1 0 6552715100)) 0)) 0)) (br m 32 (br m 16 0 (br m 8 (br m 4 0 (br m 2 (br m 1 6498971092 6552715100) (br m 1 0 6561014492))) (br m 4 (br m 2 (br m 1 0 6341933096) 0) 0))) (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6341933096 0))) (br m 4 (br m 2 (br m 1 6498971092 0) (br m 1 6552715100 6561014492)) 0)) (br m 8 (br m 4 0 (br m 2 (br m 1 6538765320 0) 0)) (br m 4 (br m 2 (br m 1 6538765320 0) 0) 0)))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6541230868 6552753648))) (br m 4 (br m 2 (br m 1 0 6541230868) (br m 1 0 6552753648)) (br m 2 (br m 1 6497156240 0) 0))) (br m 8 (br m 4 0 (br m 2 0 (br m 1 6365472588 6552715100))) 0)) (br m 16 (br m 8 0 (br m 4 (br m 2 (br m 1 0 6365472588) (br m 1 0 6552715100)) 0)) 0)) (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6365472588 6552715100))) 0) (br m 8 (br m 4 0 (br m 2 0 (br m 1 6555193300 6542011064))) (br m 4 (br m 2 (br m 1 6472943160 6472144972) 0) 0))) 0)) (br m 64 (br m 32 (br m 16 (br m 8 0 (br m 4 (br m 2 (br m 1 0 6365472588) (br m 1 0 6552715100)) 0)) 0) (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 6472943160 0) (br m 1 6472144972 0))) (br m 4 (br m 2 (br m 1 0 6555193300) (br m 1 0 6542011064)) 0)) 0)) (br m 32 0 (br m 16 0 (br m 8 (br m 4 0 (br m 2 0 (br m 1 0 6515767900))) (br m 4 (br m 2 0 (br m 1 0 6515767900)) 0))))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 0 6541230868)) (br m 2 0 (br m 1 6563955920 0))) (br m 4 (br m 2 (br m 1 0 6563955920) 0) (br m 2 (br m 1 6541230868 0) 0))) (br m 8 (br m 4 (br m 2 0 (br m 1 6563867676 6365472588)) (br m 2 0 (br m 1 6540205292 0))) (br m 4 0 (br m 2 (br m 1 0 6341933096) 0)))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6563867676) (br m 1 0 6365472588)) 0) (br m 4 (br m 2 (br m 1 0 6540205292) 0) (br m 2 0 (br m 1 6341933096 0)))) (br m 8 (br m 4 (br m 2 (br m 1 6541230868 6365472588) (br m 1 6365472588 6555193300)) 0) (br m 4 0 (br m 2 (br m 1 6472144972 0) 0))))) (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 0 6341933096))) (br m 4 (br m 2 (br m 1 6563867676 6540205292) 0) (br m 2 (br m 1 6365472588 0) 0))) 0) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6563955920 6540205292) 0) (br m 2 0 (br m 1 6563880168 6551980072))) (br m 4 (br m 2 (br m 1 6540205292 0) 0) (br m 2 0 (br m 1 6551980072 0)))) (br m 8 (br m 4 0 (br m 2 (br m 1 6341933096 0) (br m 1 6551980072 0))) 0)))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 6563867676 0) (br m 1 6540205292 0))) (br m 4 (br m 2 0 (br m 1 0 6341933096)) (br m 2 (br m 1 6365472588 0) 0))) (br m 8 (br m 4 (br m 2 (br m 1 6563955920 0) (br m 1 6540205292 0)) (br m 2 (br m 1 6540205292 0) 0)) (br m 4 (br m 2 (br m 1 0 6563880168) (br m 1 0 6551980072)) (br m 2 (br m 1 0 6551980072) 0)))) (br m 16 0 (br m 8 0 (br m 4 (br m 2 (br m 1 6341933096 6551980072) 0) 0)))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6541230868 0) (br m 1 0 6472144972)) (br m 2 (br m 1 6365472588 0) 0)) (br m 4 (br m 2 (br m 1 6365472588 0) 0) (br m 2 (br m 1 6555193300 0) 0))) (br m 8 (br m 4 (br m 2 (br m 1 0 6341933096) 0) 0) (br m 4 (br m 2 (br m 1 0 6551980072) 0) 0))) (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 6341933096 0)) (br m 2 0 (br m 1 6551980072 0))) 0) 0)))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 0 6552753648)) 0) 0) (br m 8 (br m 4 (br m 2 0 (br m 1 6498971092 6552715100)) (br m 2 0 (br m 1 0 6561014492))) (br m 4 (br m 2 (br m 1 0 6341933096) 0) 0))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6498971092) (br m 1 0 6552715100)) (br m 2 0 (br m 1 6341933096 0))) (br m 4 (br m 2 0 (br m 1 0 6561014492)) 0)) (br m 8 (br m 4 (br m 2 (br m 1 6552753648 6552715100) (br m 1 6552715100 6542011064)) 0) (br m 4 0 (br m 2 0 (br m 1 0 6515767900)))))) (br m 32 0 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 6341933096 0)) (br m 2 0 (br m 1 6551980072 0))) 0) (br m 8 (br m 4 (br m 2 (br m 1 0 6561014492) 0) 0) 0)))) (br m 64 (br m 32 (br m 16 0 (br m 8 (br m 4 (br m 2 (br m 1 0 6341933096) 0) 0) (br m 4 (br m 2 (br m 1 0 6551980072) 0) 0))) (br m 16 0 (br m 8 (br m 4 (br m 2 0 (br m 1 6561014492 0)) 0) 0))) (br m 32 0 (br m 16 0 (br m 8 (br m 4 (br m 2 0 (br m 1 0 6515767900)) 0) 0)))))))) (br m 1024 (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 0 (br m 8 (br m 4 (br m 2 0 (br m 1 6563669928 0)) 0) (br m 4 (br m 2 (br m 1 0 6563867676) 0) (br m 2 (br m 1 0 6498971092) (br m 1 0 6538765320))))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6563669928) 0) (br m 2 0 (br m 1 6563867676 0))) (br m 4 0 (br m 2 0 (br m 1 6498971092 6538765320)))) (br m 8 (br m 4 (br m 2 0 (br m 1 0 6472943160)) 0) 0))) (br m 32 (br m 16 0 (br m 8 0 (br m 4 (br m 2 (br m 1 0 6365472588) 0) (br m 2 (br m 1 0 6552715100) 0)))) (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 6563867676 0)) (br m 2 0 (br m 1 6540205292 0))) (br m 4 (br m 2 0 (br m 1 6365472588 0)) (br m 2 (br m 1 0 6341933096) 0))) 0))) (br m 64 (br m 32 (br m 16 0 (br m 8 (br m 4 (br m 2 (br m 1 0 6563867676) 0) (br m 2 (br m 1 0 6365472588) 0)) (br m 4 (br m 2 (br m 1 0 6540205292) 0) (br m 2 0 (br m 1 6341933096 0))))) (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6365472588 0))) (br m 4 0 (br m 2 0 (br m 1 6552715100 0)))) 0)) (br m 32 (br m 16 0 (br m 8 (br m 4 (br m 2 (br m 1 0 6498971092) 0) (br m 2 (br m 1 0 6552715100) (br m 1 6341933096 0))) (br m 4 0 (br m 2 (br m 1 0 6561014492) 0)))) (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 6498971092 0)) 0) (br m 4 (br m 2 (br m 1 0 6341933096) (br m 1 6552715100 0)) (br m 2 0 (br m 1 6561014492 0)))) (br m 8 (br m 4 (br m 2 (br m 1 0 6538765320) (br m 1 6538765320 0)) 0) 0))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 0 6541230868)) (br m 2 0 (br m 1 6563955920 0))) (br m 4 (br m 2 (br m 1 0 6563955920) 0) (br m 2 (br m 1 6541230868 0) 0))) (br m 8 (br m 4 0 (br m 2 0 (br m 1 0 6341933096))) (br m 4 (br m 2 (br m 1 6563867676 6540205292) 0) (br m 2 (br m 1 6365472588 0) 0)))) (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 6563867676 0) (br m 1 6540205292 0))) (br m 4 (br m 2 0 (br m 1 0 6341933096)) (br m 2 (br m 1 6365472588 0) 0))) (br m 8 (br m 4 (br m 2 (br m 1 6541230868 0) (br m 1 0 6472144972)) (br m 2 (br m 1 6365472588 0) 0)) (br m 4 (br m 2 (br m 1 6365472588 0) 0) (br m 2 (br m 1 6555193300 0) 0))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 6563867676 6365472588)) (br m 2 0 (br m 1 6540205292 0))) (br m 4 0 (br m 2 (br m 1 0 6341933096) 0))) 0) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6563955920 0) (br m 1 6540205292 0)) (br m 2 (br m 1 6540205292 0) 0)) (br m 4 (br m 2 (br m 1 0 6563880168) (br m 1 0 6551980072)) (br m 2 (br m 1 0 6551980072) 0))) (br m 8 (br m 4 (br m 2 (br m 1 0 6341933096) 0) 0) (br m 4 (br m 2 (br m 1 0 6551980072) 0) 0))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6563867676) (br m 1 0 6365472588)) 0) (br m 4 (br m 2 (br m 1 0 6540205292) 0) (br m 2 0 (br m 1 6341933096 0)))) (br m 8 (br m 4 (br m 2 (br m 1 6563955920 6540205292) 0) (br m 2 0 (br m 1 6563880168 6551980072))) (br m 4 (br m 2 (br m 1 6540205292 0) 0) (br m 2 0 (br m 1 6551980072 0))))) (br m 16 0 (br m 8 (br m 4 (br m 2 0 (br m 1 6341933096 0)) (br m 2 0 (br m 1 6551980072 0))) 0))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6541230868 6365472588) (br m 1 6365472588 6555193300)) 0) (br m 4 0 (br m 2 (br m 1 6472144972 0) 0))) (br m 8 (br m 4 0 (br m 2 (br m 1 6341933096 0) (br m 1 6551980072 0))) 0)) (br m 16 (br m 8 0 (br m 4 (br m 2 (br m 1 6341933096 6551980072) 0) 0)) 0))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 0 6497156240)) (br m 2 0 (br m 1 6541230868 0))) (br m 4 (br m 2 (br m 1 0 6541230868) 0) (br m 2 (br m 1 0 6552753648) (br m 1 6552753648 0)))) (br m 8 0 (br m 4 (br m 2 (br m 1 0 6365472588) 0) (br m 2 (br m 1 0 6552715100) 0)))) (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6365472588 0))) (br m 4 0 (br m 2 0 (br m 1 6552715100 0)))) 0)) (br m 32 (br m 16 (br m 8 0 (br m 4 (br m 2 (br m 1 0 6365472588) 0) (br m 2 (br m 1 0 6552715100) 0))) (br m 8 (br m 4 (br m 2 0 (br m 1 6472943160 0)) (br m 2 0 (br m 1 6472144972 0))) (br m 4 (br m 2 (br m 1 0 6555193300) 0) (br m 2 (br m 1 0 6542011064) 0)))) 0)) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6365472588 0))) (br m 4 0 (br m 2 0 (br m 1 6552715100 0)))) 0) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6472943160) 0) (br m 2 0 (br m 1 6555193300 0))) (br m 4 (br m 2 (br m 1 0 6472144972) 0) (br m 2 0 (br m 1 6542011064 0)))) 0)) (br m 32 0 (br m 16 0 (br m 8 0 (br m 4 0 (br m 2 (br m 1 0 6515767900) (br m 1 6515767900 0)))))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 0 (br m 4 0 (br m 2 (br m 1 6552753648 0) 0))) (br m 8 (br m 4 0 (br m 2 0 (br m 1 6341933096 0))) (br m 4 (br m 2 (br m 1 6498971092 0) 0) (br m 2 (br m 1 6552715100 6561014492) 0)))) (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 6498971092 0) 0)) (br m 4 (br m 2 (br m 1 0 6341933096) 0) (br m 2 (br m 1 6552715100 0) (br m 1 6561014492 0)))) (br m 8 (br m 4 (br m 2 (br m 1 6552753648 0) 0) (br m 2 (br m 1 6552715100 0) 0)) (br m 4 (br m 2 (br m 1 6552715100 0) 0) (br m 2 (br m 1 6542011064 0) (br m 1 0 6515767900)))))) (br m 32 0 (br m 16 (br m 8 0 (br m 4 (br m 2 (br m 1 6341933096 6551980072) 0) 0)) (br m 8 (br m 4 0 (br m 2 (br m 1 6561014492 0) 0)) 0)))) (br m 64 (br m 32 (br m 16 0 (br m 8 (br m 4 0 (br m 2 (br m 1 6341933096 0) (br m 1 6551980072 0))) 0)) (br m 16 0 (br m 8 0 (br m 4 (br m 2 (br m 1 6561014492 0) 0) 0)))) (br m 32 0 (br m 16 0 (br m 8 0 (br m 4 0 (br m 2 (br m 1 6515767900 0) 0))))))))) (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 0 (br m 8 0 (br m 4 (br m 2 0 (br m 1 6472943160 0)) 0))) (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 0 6472943160) 0)) 0) (br m 8 (br m 4 (br m 2 (br m 1 6497156240 0) 0) 0) 0))) (br m 32 0 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6541230868 0) (br m 1 6365472588 0)) (br m 2 (br m 1 0 6472144972) 0)) (br m 4 (br m 2 (br m 1 6365472588 0) (br m 1 6555193300 0)) 0)) 0))) (br m 64 (br m 32 (br m 16 0 (br m 8 (br m 4 (br m 2 (br m 1 6541230868 6365472588) 0) (br m 2 (br m 1 6365472588 6555193300) 0)) (br m 4 (br m 2 0 (br m 1 6472144972 0)) 0))) 0) (br m 32 (br m 16 0 (br m 8 (br m 4 (br m 2 (br m 1 6552753648 6552715100) 0) (br m 2 (br m 1 6552715100 6542011064) 0)) (br m 4 0 (br m 2 0 (br m 1 0 6515767900))))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6552753648 0) (br m 1 6552715100 0)) 0) (br m 4 (br m 2 (br m 1 6552715100 0) (br m 1 6542011064 0)) (br m 2 0 (br m 1 0 6515767900)))) 0)))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 0 6552753648)) 0) 0) 0) 0) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 6498971092 6552715100)) (br m 2 0 (br m 1 0 6561014492))) (br m 4 (br m 2 (br m 1 0 6341933096) 0) 0)) 0) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6341933096) 0) 0) (br m 4 (br m 2 (br m 1 0 6551980072) 0) 0)) 0))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6498971092) (br m 1 0 6552715100)) (br m 2 0 (br m 1 6341933096 0))) (br m 4 (br m 2 0 (br m 1 0 6561014492)) 0)) (br m 8 (br m 4 (br m 2 0 (br m 1 6341933096 0)) (br m 2 0 (br m 1 6551980072 0))) 0)) 0) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6552753648 6552715100) (br m 1 6552715100 6542011064)) 0) (br m 4 0 (br m 2 0 (br m 1 0 6515767900)))) (br m 8 (br m 4 (br m 2 (br m 1 0 6561014492) 0) 0) 0)) (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 6561014492 0)) 0) 0) (br m 8 (br m 4 (br m 2 0 (br m 1 0 6515767900)) 0) 0)))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 0 (br m 4 0 (br m 2 (br m 1 6552753648 0) 0))) 0) 0) (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 0 (br m 1 6341933096 0))) (br m 4 (br m 2 (br m 1 6498971092 0) 0) (br m 2 (br m 1 6552715100 6561014492) 0))) 0) (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 6341933096 0) (br m 1 6551980072 0))) 0) 0))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 0 (br m 2 (br m 1 6498971092 0) 0)) (br m 4 (br m 2 (br m 1 0 6341933096) 0) (br m 2 (br m 1 6552715100 0) (br m 1 6561014492 0)))) (br m 8 0 (br m 4 (br m 2 (br m 1 6341933096 6551980072) 0) 0))) 0) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 6552753648 0) 0) (br m 2 (br m 1 6552715100 0) 0)) (br m 4 (br m 2 (br m 1 6552715100 0) 0) (br m 2 (br m 1 6542011064 0) (br m 1 0 6515767900)))) (br m 8 (br m 4 0 (br m 2 (br m 1 6561014492 0) 0)) 0)) (br m 16 (br m 8 0 (br m 4 (br m 2 (br m 1 6561014492 0) 0) 0)) (br m 8 0 (br m 4 0 (br m 2 (br m 1 6515767900 0) 0))))))) (br m 128 (br m 64 (br m 32 (br m 16 0 (br m 8 (br m 4 (br m 2 0 (br m 1 6538765320 0)) 0) (br m 4 (br m 2 (br m 1 6538765320 0) 0) 0))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6538765320) 0) (br m 2 (br m 1 6538765320 0) 0)) 0) 0)) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 0 (br m 1 6538765320 0)) 0) (br m 4 (br m 2 (br m 1 6538765320 0) 0) 0)) (br m 8 (br m 4 0 (br m 2 0 (br m 1 0 6515767900))) (br m 4 0 (br m 2 (br m 1 0 6515767900) 0)))) (br m 16 0 (br m 8 (br m 4 0 (br m 2 (br m 1 0 6515767900) 0)) 0)))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 0 6538765320) 0) (br m 2 (br m 1 6538765320 0) 0)) 0) 0) (br m 16 (br m 8 0 (br m 4 (br m 2 0 (br m 1 0 6515767900)) (br m 2 0 (br m 1 6515767900 0)))) (br m 8 0 (br m 4 (br m 2 0 (br m 1 6515767900 0)) 0)))) (br m 32 (br m 16 0 (br m 8 (br m 4 0 (br m 2 (br m 1 0 6515767900) 0)) 0)) (br m 16 (br m 8 0 (br m 4 (br m 2 0 (br m 1 6515767900 0)) 0)) (br m 8 0 (br m 4 0 (br m 2 0 (br m 1 0 6393791952))))))))))))
private def isTight (m : ℕ) : Bool := (br m 2048 (br m 1024 (br m 512 (br m 256 (br m 128 (br m 64 false (br m 32 (br m 16 false (br m 8 (br m 4 false (br m 2 false true)) (br m 4 (br m 2 (br m 1 false true) (br m 1 true false)) (br m 2 (br m 1 false true) false)))) (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 false true) (br m 1 true false))) (br m 4 (br m 2 (br m 1 false true) (br m 1 true false)) false)) (br m 8 (br m 4 false (br m 2 (br m 1 false true) false)) false)))) (br m 64 (br m 32 (br m 16 false (br m 8 (br m 4 false (br m 2 (br m 1 false true) (br m 1 true false))) (br m 4 (br m 2 (br m 1 false true) (br m 1 true false)) false))) (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 false true) (br m 1 true false))) (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) (br m 2 false (br m 1 true false)))) (br m 8 false (br m 4 (br m 2 false (br m 1 true false)) false)))) (br m 32 (br m 16 false (br m 8 (br m 4 false (br m 2 (br m 1 false true) false)) false)) (br m 16 (br m 8 false (br m 4 (br m 2 false (br m 1 true false)) false)) false)))) (br m 128 (br m 64 false (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 false true)) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 false (br m 1 false true)))) (br m 8 (br m 4 false (br m 2 false true)) false)) (br m 16 (br m 8 (br m 4 false (br m 2 true (br m 1 true false))) (br m 4 (br m 2 false (br m 1 false true)) false)) (br m 8 (br m 4 false (br m 2 true (br m 1 false true))) (br m 4 (br m 2 (br m 1 false true) false) false))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) (br m 2 false (br m 1 false true)))) (br m 8 (br m 4 false (br m 2 false (br m 1 false true))) (br m 4 (br m 2 true (br m 1 true false)) false))) (br m 16 (br m 8 false (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) false)) (br m 8 (br m 4 false (br m 2 false (br m 1 true false))) (br m 4 (br m 2 (br m 1 true false) true) false)))) (br m 32 (br m 16 (br m 8 false (br m 4 false (br m 2 (br m 1 true false) false))) false) (br m 16 false (br m 8 (br m 4 false (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 true false) false) false))))))) (br m 256 (br m 128 (br m 64 false (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 true false)) false) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) (br m 1 false true)))) (br m 8 false (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) false)))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) false)) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 false (br m 1 true false)))) (br m 8 (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) (br m 1 true false))) (br m 4 false (br m 2 (br m 1 false true) false)))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) false) (br m 2 false (br m 1 true false))) (br m 4 false (br m 2 false true))) (br m 8 (br m 4 (br m 2 false (br m 1 true false)) (br m 2 false (br m 1 true false))) (br m 4 (br m 2 false (br m 1 true false)) (br m 2 (br m 1 false true) false)))) (br m 16 (br m 8 (br m 4 false (br m 2 false (br m 1 true false))) (br m 4 false (br m 2 false (br m 1 true false)))) (br m 8 (br m 4 (br m 2 false (br m 1 true false)) false) (br m 4 (br m 2 (br m 1 false true) (br m 1 true false)) (br m 2 false (br m 1 true false)))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 false true)) false) false) false) (br m 16 false (br m 8 (br m 4 (br m 2 (br m 1 false true) (br m 1 true false)) false) false))))) (br m 128 (br m 64 false (br m 32 (br m 16 (br m 8 false (br m 4 (br m 2 false (br m 1 true false)) false)) false) (br m 16 (br m 8 (br m 4 (br m 2 true false) (br m 2 true false)) (br m 4 (br m 2 false (br m 1 true false)) false)) (br m 8 (br m 4 (br m 2 true false) (br m 2 true false)) (br m 4 false (br m 2 false (br m 1 false true))))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 false true) false)) false) (br m 8 (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) (br m 2 (br m 1 false true) false)) (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) false))) (br m 16 false (br m 8 (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) false) (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) (br m 2 false (br m 1 false true)))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 true false) false) false) false) false) false))))) (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 false (br m 8 (br m 4 false (br m 2 false true)) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 false (br m 1 false true))))) (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) (br m 2 false (br m 1 false true)))) (br m 8 false (br m 4 false (br m 2 (br m 1 true false) false))))) (br m 32 (br m 16 false (br m 8 (br m 4 false (br m 2 false true)) false)) (br m 16 (br m 8 (br m 4 false (br m 2 false (br m 1 false true))) (br m 4 (br m 2 true (br m 1 true false)) false)) false))) (br m 64 (br m 32 (br m 16 false (br m 8 (br m 4 false (br m 2 true (br m 1 true false))) (br m 4 (br m 2 false (br m 1 false true)) false))) (br m 16 (br m 8 false (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) false)) false)) (br m 32 (br m 16 false (br m 8 (br m 4 false (br m 2 true (br m 1 false true))) (br m 4 (br m 2 (br m 1 false true) false) false))) (br m 16 (br m 8 (br m 4 false (br m 2 false (br m 1 true false))) (br m 4 (br m 2 (br m 1 true false) true) false)) (br m 8 (br m 4 false (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 true false) false) false)))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 false true)) (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) (br m 2 (br m 1 true false) false))) (br m 8 (br m 4 false (br m 2 false true)) false)) (br m 16 (br m 8 false (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) false)) false)) (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 false true)) false) (br m 8 (br m 4 false (br m 2 false true)) (br m 4 (br m 2 true false) false))) false)) (br m 64 (br m 32 (br m 16 (br m 8 false (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) false)) false) (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 true false) (br m 1 true false))) (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) false)) false)) (br m 32 false (br m 16 false (br m 8 (br m 4 false (br m 2 false (br m 1 false true))) (br m 4 (br m 2 false (br m 1 false true)) false))))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 false true)) (br m 2 false (br m 1 true false))) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 true false) false))) (br m 8 (br m 4 (br m 2 false true) (br m 2 false (br m 1 true false))) (br m 4 false (br m 2 (br m 1 false true) false)))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) false) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 false (br m 1 true false)))) (br m 8 (br m 4 true false) (br m 4 false (br m 2 (br m 1 true false) false))))) (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 false (br m 1 false true))) (br m 4 (br m 2 true false) (br m 2 (br m 1 true false) false))) false) (br m 16 (br m 8 (br m 4 (br m 2 true false) (br m 2 false true)) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 false (br m 1 true false)))) (br m 8 (br m 4 false (br m 2 (br m 1 true false) (br m 1 true false))) false)))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 true false) (br m 1 true false))) (br m 4 (br m 2 false (br m 1 false true)) (br m 2 (br m 1 true false) false))) (br m 8 (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) (br m 2 (br m 1 false true) false)))) (br m 16 false (br m 8 false (br m 4 (br m 2 true false) false)))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 true false) (br m 1 false true)) (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 (br m 1 true false) false))) (br m 8 (br m 4 (br m 2 (br m 1 false true) false) false) (br m 4 (br m 2 (br m 1 false true) false) false))) (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 true false)) (br m 2 false (br m 1 true false))) false) false)))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 false true)) false) false) (br m 8 (br m 4 (br m 2 false true) (br m 2 false (br m 1 false true))) (br m 4 (br m 2 (br m 1 false true) false) false))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) (br m 2 false (br m 1 true false))) (br m 4 (br m 2 false (br m 1 false true)) false)) (br m 8 (br m 4 true false) (br m 4 false (br m 2 false (br m 1 false true)))))) (br m 32 false (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 true false)) (br m 2 false (br m 1 true false))) false) (br m 8 (br m 4 (br m 2 (br m 1 false true) false) false) false)))) (br m 64 (br m 32 (br m 16 false (br m 8 (br m 4 (br m 2 (br m 1 false true) false) false) (br m 4 (br m 2 (br m 1 false true) false) false))) (br m 16 false (br m 8 (br m 4 (br m 2 false (br m 1 true false)) false) false))) (br m 32 false (br m 16 false (br m 8 (br m 4 (br m 2 false (br m 1 false true)) false) false)))))))) (br m 1024 (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 false (br m 8 (br m 4 (br m 2 false (br m 1 true false)) false) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) (br m 1 false true))))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) false) (br m 2 false (br m 1 true false))) (br m 4 false (br m 2 false true))) (br m 8 (br m 4 (br m 2 false (br m 1 false true)) false) false))) (br m 32 (br m 16 false (br m 8 false (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) false)))) (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 true false)) (br m 2 false (br m 1 true false))) (br m 4 (br m 2 false (br m 1 true false)) (br m 2 (br m 1 false true) false))) false))) (br m 64 (br m 32 (br m 16 false (br m 8 (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) false)) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 false (br m 1 true false))))) (br m 16 (br m 8 (br m 4 false (br m 2 false (br m 1 true false))) (br m 4 false (br m 2 false (br m 1 true false)))) false)) (br m 32 (br m 16 false (br m 8 (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) (br m 1 true false))) (br m 4 false (br m 2 (br m 1 false true) false)))) (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 true false)) false) (br m 4 (br m 2 (br m 1 false true) (br m 1 true false)) (br m 2 false (br m 1 true false)))) (br m 8 (br m 4 (br m 2 (br m 1 false true) (br m 1 true false)) false) false))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 false true)) (br m 2 false (br m 1 true false))) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 true false) false))) (br m 8 (br m 4 false (br m 2 false (br m 1 false true))) (br m 4 (br m 2 true false) (br m 2 (br m 1 true false) false)))) (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 true false) (br m 1 true false))) (br m 4 (br m 2 false (br m 1 false true)) (br m 2 (br m 1 true false) false))) (br m 8 (br m 4 (br m 2 (br m 1 true false) (br m 1 false true)) (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 (br m 1 true false) false))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false true) (br m 2 false (br m 1 true false))) (br m 4 false (br m 2 (br m 1 false true) false))) false) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) (br m 2 (br m 1 false true) false))) (br m 8 (br m 4 (br m 2 (br m 1 false true) false) false) (br m 4 (br m 2 (br m 1 false true) false) false))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) false) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 false (br m 1 true false)))) (br m 8 (br m 4 (br m 2 true false) (br m 2 false true)) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 false (br m 1 true false))))) (br m 16 false (br m 8 (br m 4 (br m 2 false (br m 1 true false)) (br m 2 false (br m 1 true false))) false))) (br m 32 (br m 16 (br m 8 (br m 4 true false) (br m 4 false (br m 2 (br m 1 true false) false))) (br m 8 (br m 4 false (br m 2 (br m 1 true false) (br m 1 true false))) false)) (br m 16 (br m 8 false (br m 4 (br m 2 true false) false)) false))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 false true)) (br m 2 false (br m 1 true false))) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) (br m 1 true false)))) (br m 8 false (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) false)))) (br m 16 (br m 8 (br m 4 false (br m 2 false (br m 1 true false))) (br m 4 false (br m 2 false (br m 1 true false)))) false)) (br m 32 (br m 16 (br m 8 false (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) false))) (br m 8 (br m 4 (br m 2 false (br m 1 true false)) (br m 2 false (br m 1 true false))) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 false true) false)))) false)) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 false (br m 1 true false))) (br m 4 false (br m 2 false (br m 1 true false)))) false) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) false) (br m 2 false (br m 1 true false))) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 false (br m 1 true false)))) false)) (br m 32 false (br m 16 false (br m 8 false (br m 4 false (br m 2 (br m 1 false true) (br m 1 true false)))))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 false (br m 4 false (br m 2 (br m 1 true false) false))) (br m 8 (br m 4 false (br m 2 false (br m 1 true false))) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 true false)))) (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 true false) (br m 1 true false)))) (br m 8 (br m 4 (br m 2 (br m 1 true false) false) (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 (br m 1 true false) (br m 1 false true)))))) (br m 32 false (br m 16 (br m 8 false (br m 4 (br m 2 true false) false)) (br m 8 (br m 4 false (br m 2 (br m 1 true false) false)) false)))) (br m 64 (br m 32 (br m 16 false (br m 8 (br m 4 false (br m 2 (br m 1 true false) (br m 1 true false))) false)) (br m 16 false (br m 8 false (br m 4 (br m 2 (br m 1 true false) false) false)))) (br m 32 false (br m 16 false (br m 8 false (br m 4 false (br m 2 (br m 1 true false) false))))))))) (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 false (br m 8 false (br m 4 (br m 2 false (br m 1 true false)) false))) (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 false true) false)) false) (br m 8 (br m 4 (br m 2 (br m 1 true false) false) false) false))) (br m 32 false (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) (br m 2 (br m 1 false true) false)) (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) false)) false))) (br m 64 (br m 32 (br m 16 false (br m 8 (br m 4 (br m 2 true false) (br m 2 true false)) (br m 4 (br m 2 false (br m 1 true false)) false))) false) (br m 32 (br m 16 false (br m 8 (br m 4 (br m 2 true false) (br m 2 true false)) (br m 4 false (br m 2 false (br m 1 false true))))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) false) (br m 4 (br m 2 (br m 1 true false) (br m 1 true false)) (br m 2 false (br m 1 false true)))) false)))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 false true)) false) false) false) false) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false true) (br m 2 false (br m 1 false true))) (br m 4 (br m 2 (br m 1 false true) false) false)) false) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) false) false) (br m 4 (br m 2 (br m 1 false true) false) false)) false))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) (br m 1 false true)) (br m 2 false (br m 1 true false))) (br m 4 (br m 2 false (br m 1 false true)) false)) (br m 8 (br m 4 (br m 2 false (br m 1 true false)) (br m 2 false (br m 1 true false))) false)) false) (br m 32 (br m 16 (br m 8 (br m 4 true false) (br m 4 false (br m 2 false (br m 1 false true)))) (br m 8 (br m 4 (br m 2 (br m 1 false true) false) false) false)) (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 true false)) false) false) (br m 8 (br m 4 (br m 2 false (br m 1 false true)) false) false)))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 false (br m 4 false (br m 2 (br m 1 true false) false))) false) false) (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 false (br m 1 true false))) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 true false))) false) (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 true false) (br m 1 true false))) false) false))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 false (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 true false) (br m 1 true false)))) (br m 8 false (br m 4 (br m 2 true false) false))) false) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 true false) false) (br m 2 (br m 1 true false) false)) (br m 4 (br m 2 (br m 1 true false) false) (br m 2 (br m 1 true false) (br m 1 false true)))) (br m 8 (br m 4 false (br m 2 (br m 1 true false) false)) false)) (br m 16 (br m 8 false (br m 4 (br m 2 (br m 1 true false) false) false)) (br m 8 false (br m 4 false (br m 2 (br m 1 true false) false))))))) (br m 128 (br m 64 (br m 32 (br m 16 false (br m 8 (br m 4 (br m 2 false (br m 1 true false)) false) (br m 4 (br m 2 (br m 1 true false) false) false))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 true false) false)) false) false)) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 false (br m 1 true false)) false) (br m 4 (br m 2 (br m 1 true false) false) false)) (br m 8 (br m 4 false (br m 2 false (br m 1 false true))) (br m 4 false (br m 2 (br m 1 false true) false)))) (br m 16 false (br m 8 (br m 4 false (br m 2 (br m 1 false true) false)) false)))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 false true) false) (br m 2 (br m 1 true false) false)) false) false) (br m 16 (br m 8 false (br m 4 (br m 2 false (br m 1 false true)) (br m 2 false (br m 1 true false)))) (br m 8 false (br m 4 (br m 2 false (br m 1 true false)) false)))) (br m 32 (br m 16 false (br m 8 (br m 4 false (br m 2 (br m 1 false true) false)) false)) (br m 16 (br m 8 false (br m 4 (br m 2 false (br m 1 true false)) false)) (br m 8 false (br m 4 false (br m 2 false (br m 1 false true))))))))))))
private def isValidP9 (p : ℕ) : Bool := (br p 256 (br p 128 (br p 64 (br p 32 (br p 16 (br p 8 false (br p 4 (br p 2 (br p 1 false true) (br p 1 true false)) (br p 2 (br p 1 false true) true))) (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 false true) true)) (br p 4 (br p 2 false true) false))) (br p 16 (br p 8 false (br p 4 (br p 2 (br p 1 false true) (br p 1 true false)) (br p 2 (br p 1 false true) true))) (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 true false)) (br p 2 (br p 1 false true) (br p 1 true false))) (br p 4 (br p 2 (br p 1 false true) (br p 1 true false)) (br p 2 (br p 1 false true) false))))) (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 true false) true)) (br p 4 (br p 2 true (br p 1 true false)) (br p 2 (br p 1 true false) true))) (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 true false) (br p 1 true false))) (br p 4 (br p 2 (br p 1 true false) true) (br p 2 (br p 1 true false) (br p 1 true false))))) (br p 16 (br p 8 true (br p 4 false (br p 2 (br p 1 true false) true))) (br p 8 (br p 4 true (br p 2 true (br p 1 true false))) (br p 4 (br p 2 true false) (br p 2 true (br p 1 false true))))))) (br p 64 (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 false true) true)) (br p 4 (br p 2 (br p 1 false true) (br p 1 true false)) (br p 2 (br p 1 false true) (br p 1 true false)))) (br p 8 (br p 4 (br p 2 (br p 1 false true) false) (br p 2 false (br p 1 true false))) (br p 4 (br p 2 (br p 1 false true) (br p 1 true false)) (br p 2 false (br p 1 true false))))) (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 false true) true) (br p 2 (br p 1 false true) (br p 1 false true))) (br p 4 (br p 2 (br p 1 false true) (br p 1 true false)) (br p 2 (br p 1 false true) (br p 1 true false)))) (br p 8 (br p 4 (br p 2 (br p 1 false true) false) (br p 2 (br p 1 false true) (br p 1 true false))) (br p 4 (br p 2 (br p 1 false true) (br p 1 true false)) (br p 2 (br p 1 false true) (br p 1 true false)))))) (br p 32 (br p 16 (br p 8 (br p 4 false (br p 2 true false)) (br p 4 (br p 2 (br p 1 true false) (br p 1 true false)) (br p 2 true (br p 1 true false)))) (br p 8 (br p 4 (br p 2 (br p 1 false true) false) (br p 2 (br p 1 true false) (br p 1 true false))) (br p 4 (br p 2 (br p 1 true false) (br p 1 true false)) (br p 2 (br p 1 true false) (br p 1 false true))))) (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 true false) (br p 1 true false)) false) false) (br p 8 (br p 4 (br p 2 true (br p 1 true false)) (br p 2 true false)) (br p 4 (br p 2 true false) (br p 2 true (br p 1 false true)))))))) (br p 128 (br p 64 (br p 32 (br p 16 (br p 8 false true) (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 true (br p 1 false true))) (br p 4 (br p 2 (br p 1 true false) false) (br p 2 (br p 1 true false) false)))) (br p 16 (br p 8 false (br p 4 (br p 2 true false) true)) (br p 8 (br p 4 true (br p 2 (br p 1 false true) true)) (br p 4 (br p 2 (br p 1 true false) false) (br p 2 (br p 1 true false) false))))) (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 true false) true)) (br p 4 (br p 2 false (br p 1 true false)) (br p 2 false true))) (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 true false) (br p 1 true false))) false)) (br p 16 (br p 8 (br p 4 true (br p 2 false true)) (br p 4 (br p 2 true false) (br p 2 false true))) (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 true false)) false) (br p 4 (br p 2 false (br p 1 false true)) (br p 2 false (br p 1 false true))))))) (br p 64 (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 true false) (br p 1 true false))) (br p 4 true (br p 2 true (br p 1 true false)))) (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 false (br p 1 true false))) (br p 4 true (br p 2 (br p 1 true false) false)))) (br p 16 (br p 8 (br p 4 (br p 2 true (br p 1 false true)) true) (br p 4 (br p 2 (br p 1 false true) false) (br p 2 (br p 1 true false) false))) (br p 8 (br p 4 (br p 2 true (br p 1 true false)) (br p 2 (br p 1 true false) true)) (br p 4 false (br p 2 (br p 1 true false) (br p 1 true false)))))) (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 true false) false)) (br p 4 true (br p 2 false (br p 1 false true)))) (br p 8 (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 true false) (br p 1 true false))) (br p 4 true (br p 2 false (br p 1 false true))))) (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 true false) (br p 1 true false)) false) (br p 4 false (br p 2 (br p 1 false true) (br p 1 false true)))) (br p 8 (br p 4 (br p 2 false (br p 1 true false)) (br p 2 false (br p 1 true false))) (br p 4 (br p 2 (br p 1 false true) (br p 1 false true)) (br p 2 (br p 1 false true) (br p 1 false true)))))))))
private def p9ToBits3 (p : ℕ) : List ℕ := (br p 256 (br p 128 (br p 64 (br p 32 (br p 16 (br p 8 [] (br p 4 (br p 2 (br p 1 [] [0, 1, 2, 4]) (br p 1 [3, 4] [])) (br p 2 (br p 1 [] [1, 2, 5]) (br p 1 [0, 5] [2])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [3, 4]) (br p 1 [] [4])) (br p 2 (br p 1 [] [5]) (br p 1 [0, 1, 2, 3, 4, 5] [2]))) (br p 4 (br p 2 [] (br p 1 [4] [3])) []))) (br p 16 (br p 8 [] (br p 4 (br p 2 (br p 1 [] [1, 2, 6]) (br p 1 [6] [])) (br p 2 (br p 1 [] [0, 1, 2, 5, 6]) (br p 1 [1, 7] [7])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [0, 6]) (br p 1 [0, 1, 2, 3, 4, 6] [])) (br p 2 (br p 1 [] [2, 7]) (br p 1 [0, 3, 7] []))) (br p 4 (br p 2 (br p 1 [] [1]) (br p 1 [1] [])) (br p 2 (br p 1 [] [7]) []))))) (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [] [0, 1, 2, 4]) (br p 1 [] [1, 3, 4])) (br p 2 (br p 1 [2, 5] []) (br p 1 [0, 3] [4]))) (br p 4 (br p 2 (br p 1 [0, 1, 2, 4] [1, 2, 4]) (br p 1 [4] [])) (br p 2 (br p 1 [2] []) (br p 1 [0, 1] [1, 3, 5])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [4]) (br p 1 [] [2, 4])) (br p 2 (br p 1 [2, 3] []) (br p 1 [3] []))) (br p 4 (br p 2 (br p 1 [2, 3, 4] []) (br p 1 [1, 4] [3, 4])) (br p 2 (br p 1 [2, 3] []) (br p 1 [1, 5] []))))) (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [1, 6] [1]) [1, 3]) (br p 2 (br p 1 [0, 4] [2]) (br p 1 [3, 7] [6, 7]))) (br p 4 [] (br p 2 (br p 1 [1] []) (br p 1 [1, 7] [7])))) (br p 8 (br p 4 (br p 2 (br p 1 [0, 3] [0, 2]) (br p 1 [3] [2, 6])) (br p 2 (br p 1 [3, 7] [2, 7]) (br p 1 [7] []))) (br p 4 (br p 2 (br p 1 [4] [2, 3, 6]) []) (br p 2 (br p 1 [5, 7] [7]) (br p 1 [] [7]))))))) (br p 64 (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [] [2, 5]) (br p 1 [] [3])) (br p 2 (br p 1 [] [2]) (br p 1 [0, 1, 2, 3, 4, 5] [4]))) (br p 4 (br p 2 (br p 1 [] [2]) (br p 1 [4, 5] [])) (br p 2 (br p 1 [] [2, 4]) (br p 1 [5] [])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [0, 1]) []) (br p 2 [] (br p 1 [0, 1, 2, 3, 4, 5] []))) (br p 4 (br p 2 (br p 1 [] [4]) (br p 1 [4, 5] [])) (br p 2 [] (br p 1 [4] []))))) (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [] [2, 6]) (br p 1 [7] [5])) (br p 2 (br p 1 [] [2, 6]) (br p 1 [] [6]))) (br p 4 (br p 2 (br p 1 [] [2, 6]) (br p 1 [3] [])) (br p 2 (br p 1 [] [2, 6]) (br p 1 [3] [])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [6, 7]) []) (br p 2 (br p 1 [] [7]) (br p 1 [6] []))) (br p 4 (br p 2 (br p 1 [] [5, 7]) (br p 1 [5] [])) (br p 2 (br p 1 [] [0, 6, 7]) (br p 1 [0, 7] [])))))) (br p 32 (br p 16 (br p 8 (br p 4 [] (br p 2 (br p 1 [2] [5]) [])) (br p 4 (br p 2 (br p 1 [2, 4, 5] []) (br p 1 [4, 5] [])) (br p 2 (br p 1 [1, 2] [2, 5]) (br p 1 [1, 3] [])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [2]) []) (br p 2 (br p 1 [2, 3] []) (br p 1 [2] []))) (br p 4 (br p 2 (br p 1 [0, 2, 3, 4, 5] []) (br p 1 [4, 5] [])) (br p 2 (br p 1 [2, 3] []) (br p 1 [] [2, 4]))))) (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [5] []) (br p 1 [6] [])) []) []) (br p 8 (br p 4 (br p 2 [2, 7] (br p 1 [6] [])) (br p 2 [7] [])) (br p 4 (br p 2 [7] []) (br p 2 (br p 1 [0, 3, 7] [7]) (br p 1 [] [6])))))))) (br p 128 (br p 64 (br p 32 (br p 16 (br p 8 [] (br p 4 (br p 2 (br p 1 [1, 6] [1]) (br p 1 [0, 2] [4])) (br p 2 [1, 5] (br p 1 [5, 7] [6, 7])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [4, 6]) (br p 1 [] [4, 6])) (br p 2 (br p 1 [7] [3]) (br p 1 [] [6]))) (br p 4 (br p 2 (br p 1 [3] []) []) (br p 2 (br p 1 [6] []) [])))) (br p 16 (br p 8 [] (br p 4 (br p 2 (br p 1 [1] [1, 4]) []) (br p 2 [1, 5] (br p 1 [7] [0, 5, 7])))) (br p 8 (br p 4 (br p 2 (br p 1 [0, 1, 2, 3, 4, 6] [6]) (br p 1 [0, 1, 2, 3, 4, 6] [4])) (br p 2 (br p 1 [] [3]) (br p 1 [5] [0, 7]))) (br p 4 (br p 2 (br p 1 [4] []) []) (br p 2 (br p 1 [5] []) []))))) (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [] [1, 4, 6]) (br p 1 [] [0, 1, 3, 4, 6])) (br p 2 (br p 1 [6] []) (br p 1 [1, 7] [7]))) (br p 4 (br p 2 [] (br p 1 [1] [])) (br p 2 [] (br p 1 [1, 7] [7])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [4, 6]) (br p 1 [] [4, 6])) (br p 2 (br p 1 [5] []) (br p 1 [5] []))) [])) (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [1] [1, 2]) [1, 3]) (br p 2 [] (br p 1 [7] [0, 3, 7]))) (br p 4 (br p 2 (br p 1 [6] [1, 6]) []) (br p 2 [] [7]))) (br p 8 (br p 4 (br p 2 (br p 1 [] [2, 3]) (br p 1 [1] [])) []) (br p 4 (br p 2 [] (br p 1 [] [1, 4])) (br p 2 [] (br p 1 [] [5]))))))) (br p 64 (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [] [0, 6]) (br p 1 [] [4, 7])) (br p 2 (br p 1 [0, 1, 2, 4, 5, 6] []) (br p 1 [0, 5, 7] []))) (br p 4 (br p 2 (br p 1 [0, 5] [0, 4]) (br p 1 [5, 7] [4, 7])) (br p 2 (br p 1 [5] [4, 6]) (br p 1 [7] [])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [6, 7]) (br p 1 [] [7])) (br p 2 [] (br p 1 [6] []))) (br p 4 (br p 2 [4, 7] [7]) (br p 2 (br p 1 [6] []) [])))) (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [0, 1, 2, 4, 5, 6] [6]) (br p 1 [] [5])) (br p 2 (br p 1 [0, 1, 2, 4, 5, 6] [2]) (br p 1 [3] [0, 7]))) (br p 4 (br p 2 (br p 1 [] [4, 5]) []) (br p 2 (br p 1 [1] []) []))) (br p 8 (br p 4 (br p 2 (br p 1 [0, 6, 7] [7]) (br p 1 [5] [])) (br p 2 (br p 1 [3] []) (br p 1 [3, 5, 6, 7] [7]))) (br p 4 [] (br p 2 (br p 1 [0, 7] []) (br p 1 [7] [])))))) (br p 32 (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [] [1]) (br p 1 [] [7])) (br p 2 (br p 1 [1] []) [])) (br p 4 (br p 2 (br p 1 [2] [4, 5, 6]) (br p 1 [3, 7] [7])) (br p 2 [] (br p 1 [] [7])))) (br p 8 (br p 4 (br p 2 (br p 1 [] [3, 7]) (br p 1 [] [0, 6, 7])) (br p 2 (br p 1 [3] []) (br p 1 [0, 7] []))) (br p 4 (br p 2 [7] (br p 1 [0, 5, 7] [7])) (br p 2 [] (br p 1 [] [6]))))) (br p 16 (br p 8 (br p 4 (br p 2 (br p 1 [2] []) (br p 1 [3] [])) []) (br p 4 [] (br p 2 (br p 1 [] [1, 2]) (br p 1 [] [3])))) (br p 8 (br p 4 (br p 2 [] (br p 1 [0, 7] [])) (br p 2 [] (br p 1 [7] []))) (br p 4 (br p 2 (br p 1 [] [7]) (br p 1 [] [5])) (br p 2 (br p 1 [] [3]) (br p 1 [] [0])))))))))
private def toP9 (m : ℕ) : ℕ := ((m / 1) % 2) * 1 + ((m / 2) % 2) * 2 + ((m / 4) % 2) * 4 + ((m / 16) % 2) * 8 + ((m / 32) % 2) * 16 + ((m / 64) % 2) * 32 + ((m / 256) % 2) * 64 + ((m / 512) % 2) * 128 + ((m / 1024) % 2) * 256
private def d4FlipA (m : ℕ) : ℕ :=
  ((m / 1) % 2) * 1 + ((m / 2) % 2) * 2 + ((m / 4) % 2) * 4 + ((m / 8) % 2) * 8 + ((m / 64) % 2) * 16 + ((m / 128) % 2) * 32 + ((m / 16) % 2) * 64 + ((m / 32) % 2) * 128 + ((m / 1024) % 2) * 256 + ((m / 2048) % 2) * 512 + ((m / 256) % 2) * 1024 + ((m / 512) % 2) * 2048
private def d4FlipB (m : ℕ) : ℕ :=
  ((m / 4) % 2) * 1 + ((m / 8) % 2) * 2 + ((m / 1) % 2) * 4 + ((m / 2) % 2) * 8 + ((m / 16) % 2) * 16 + ((m / 32) % 2) * 32 + ((m / 64) % 2) * 64 + ((m / 128) % 2) * 128 + ((m / 512) % 2) * 256 + ((m / 256) % 2) * 512 + ((m / 2048) % 2) * 1024 + ((m / 1024) % 2) * 2048
private def d4SwapAB (m : ℕ) : ℕ :=
  ((m / 16) % 2) * 1 + ((m / 32) % 2) * 2 + ((m / 64) % 2) * 4 + ((m / 128) % 2) * 8 + ((m / 1) % 2) * 16 + ((m / 2) % 2) * 32 + ((m / 4) % 2) * 64 + ((m / 8) % 2) * 128 + ((m / 256) % 2) * 256 + ((m / 1024) % 2) * 512 + ((m / 512) % 2) * 1024 + ((m / 2048) % 2) * 2048
private def re21 (m : ℕ) : ℕ :=
  ((m / 2) % 2) * 1 + ((m / 1) % 2) * 2 + ((m / 8) % 2) * 4 + ((m / 4) % 2) * 8 + ((m / 32) % 2) * 16 + ((m / 16) % 2) * 32 + ((m / 128) % 2) * 64 + ((m / 64) % 2) * 128 + ((m / 256) % 2) * 256 + ((m / 512) % 2) * 512 + ((m / 1024) % 2) * 1024 + ((m / 2048) % 2) * 2048
private def re10 (m : ℕ) : ℕ :=
  ((m / 1) % 2) * 1 + ((m / 4) % 2) * 2 + ((m / 2) % 2) * 4 + ((m / 8) % 2) * 8 + ((m / 256) % 2) * 16 + ((m / 512) % 2) * 32 + ((m / 1024) % 2) * 64 + ((m / 2048) % 2) * 128 + ((m / 16) % 2) * 256 + ((m / 32) % 2) * 512 + ((m / 64) % 2) * 1024 + ((m / 128) % 2) * 2048
private def re11 (m : ℕ) : ℕ :=
  ((m / 4) % 2) * 1 + ((m / 1) % 2) * 2 + ((m / 8) % 2) * 4 + ((m / 2) % 2) * 8 + ((m / 512) % 2) * 16 + ((m / 256) % 2) * 32 + ((m / 2048) % 2) * 64 + ((m / 1024) % 2) * 128 + ((m / 16) % 2) * 256 + ((m / 32) % 2) * 512 + ((m / 64) % 2) * 1024 + ((m / 128) % 2) * 2048
private def re00 (m : ℕ) : ℕ :=
  ((m / 16) % 2) * 1 + ((m / 64) % 2) * 2 + ((m / 32) % 2) * 4 + ((m / 128) % 2) * 8 + ((m / 256) % 2) * 16 + ((m / 1024) % 2) * 32 + ((m / 512) % 2) * 64 + ((m / 2048) % 2) * 128 + ((m / 1) % 2) * 256 + ((m / 2) % 2) * 512 + ((m / 4) % 2) * 1024 + ((m / 8) % 2) * 2048
private def re01 (m : ℕ) : ℕ :=
  ((m / 64) % 2) * 1 + ((m / 16) % 2) * 2 + ((m / 128) % 2) * 4 + ((m / 32) % 2) * 8 + ((m / 1024) % 2) * 16 + ((m / 256) % 2) * 32 + ((m / 2048) % 2) * 64 + ((m / 512) % 2) * 128 + ((m / 1) % 2) * 256 + ((m / 2) % 2) * 512 + ((m / 4) % 2) * 1024 + ((m / 8) % 2) * 2048
private def faceA0 (m : ℕ) : ℕ :=
  ((m / 16) % 2) * 1 + ((m / 256) % 2) * 2 + ((m / 512) % 2) * 4 + ((m / 32) % 2) * 8
private def faceB0 (m : ℕ) : ℕ :=
  ((m / 1) % 2) * 1 + ((m / 256) % 2) * 2 + ((m / 1024) % 2) * 4 + ((m / 2) % 2) * 8
private def faceC0 (m : ℕ) : ℕ :=
  ((m / 1) % 2) * 1 + ((m / 16) % 2) * 2 + ((m / 64) % 2) * 4 + ((m / 4) % 2) * 8
private def actWFlipA (f : ℕ) (w : WData) : WData := match f with
  | 0 => ⟨w.wt, w.x0, -w.x1, w.x2, w.x3, -w.x4, w.x5, w.x6, w.x7, -w.x8, w.x9⟩
  | 1 => ⟨w.wt, w.x0, -w.x1, w.x2, -w.x3, -w.x4, w.x5, w.x6, w.x7, w.x8, -w.x9⟩
  | 2 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 3 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 4 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 5 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 6 => ⟨w.wt, w.x0, w.x1, -w.x2, -w.x3, -w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 7 => ⟨w.wt, w.x0, -w.x1, w.x2, w.x3, -w.x4, w.x5, w.x6, -w.x7, w.x8, -w.x9⟩
  | 8 => ⟨w.wt, w.x0, -w.x1, w.x2, -w.x3, -w.x4, w.x5, w.x6, w.x7, w.x8, -w.x9⟩
  | 9 => ⟨w.wt, -w.x0, w.x1, w.x2, -w.x3, w.x4, w.x5, -w.x6, w.x7, w.x8, w.x9⟩
  | 10 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 11 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 12 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 13 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 14 => ⟨w.wt, w.x0, -w.x1, w.x2, w.x3, -w.x4, w.x5, w.x6, -w.x7, w.x8, -w.x9⟩
  | _ => w
private def actWFlipB (f : ℕ) (w : WData) : WData := match f with
  | 0 => ⟨w.wt, -w.x0, w.x1, w.x2, -w.x3, w.x4, w.x5, w.x6, -w.x7, w.x8, w.x9⟩
  | 1 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 2 => ⟨w.wt, w.x0, -w.x1, w.x2, -w.x3, -w.x4, w.x5, w.x6, w.x7, w.x8, -w.x9⟩
  | 3 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 4 => ⟨w.wt, w.x0, -w.x1, w.x2, -w.x3, -w.x4, w.x5, w.x6, w.x7, w.x8, -w.x9⟩
  | 5 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 6 => ⟨w.wt, -w.x0, w.x1, w.x2, -w.x3, w.x4, w.x5, -w.x6, w.x7, w.x8, w.x9⟩
  | 7 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 8 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 9 => ⟨w.wt, w.x0, w.x1, -w.x2, -w.x3, -w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 10 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 11 => ⟨w.wt, w.x0, -w.x1, w.x2, w.x3, -w.x4, w.x5, w.x6, -w.x7, w.x8, -w.x9⟩
  | 12 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 13 => ⟨w.wt, w.x0, -w.x1, w.x2, w.x3, -w.x4, w.x5, w.x6, -w.x7, w.x8, -w.x9⟩
  | 14 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | _ => w
private def actWSwapAB (f : ℕ) (w : WData) : WData := match f with
  | 0 => ⟨w.wt, w.x1, w.x0, w.x2, w.x4, w.x3, -w.x5, w.x6, w.x8, w.x7, -w.x9⟩
  | 1 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 2 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 3 => ⟨w.wt, w.x0, w.x1, -w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 4 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 5 => ⟨w.wt, w.x0, w.x1, -w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 6 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 7 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 8 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 9 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 10 => ⟨w.wt, w.x0, w.x1, -w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 11 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 12 => ⟨w.wt, w.x0, w.x1, -w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 13 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | 14 => ⟨w.wt, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x8, w.x9⟩
  | _ => w
private def embD0 (m : ℕ) : ℕ :=
  ((m / 1) % 2) * 8 + ((m / 2) % 2) * 512 + ((m / 4) % 2) * 16384 + ((m / 8) % 2) * 262144 + ((m / 16) % 2) * 4 + ((m / 32) % 2) * 256 + ((m / 64) % 2) * 4194304 + ((m / 128) % 2) * 67108864 + ((m / 256) % 2) * 2 + ((m / 512) % 2) * 8192 + ((m / 1024) % 2) * 2097152 + ((m / 2048) % 2) * 536870912
private def embC0New (m : ℕ) : ℕ :=
  ((m / 2) % 2) * 64 + ((m / 8) % 2) * 65536 + ((m / 32) % 2) * 32 + ((m / 128) % 2) * 16777216 + ((m / 256) % 2) * 1 + ((m / 512) % 2) * 4096 + ((m / 1024) % 2) * 1048576 + ((m / 2048) % 2) * 268435456
private def embB0New (m : ℕ) : ℕ :=
  ((m / 8) % 2) * 2048 + ((m / 32) % 2) * 16 + ((m / 128) % 2) * 8388608 + ((m / 512) % 2) * 128 + ((m / 2048) % 2) * 33554432
private def embA0New (m : ℕ) : ℕ :=
  ((m / 8) % 2) * 1024 + ((m / 128) % 2) * 32768 + ((m / 2048) % 2) * 131072
private def extD1P9 (g : ℕ) : ℕ :=
  ((g / 64) % 2) * 1 + ((g / 2048) % 2) * 2 + ((g / 65536) % 2) * 4 + ((g / 32) % 2) * 8 + ((g / 1024) % 2) * 16 + ((g / 16777216) % 2) * 32 + ((g / 16) % 2) * 64 + ((g / 32768) % 2) * 128 + ((g / 8388608) % 2) * 256
private def extC1P9 (g : ℕ) : ℕ :=
  ((g / 512) % 2) * 1 + ((g / 2048) % 2) * 2 + ((g / 262144) % 2) * 4 + ((g / 256) % 2) * 8 + ((g / 1024) % 2) * 16 + ((g / 67108864) % 2) * 32 + ((g / 128) % 2) * 64 + ((g / 131072) % 2) * 128 + ((g / 33554432) % 2) * 256
private def extB1P9 (g : ℕ) : ℕ :=
  ((g / 16384) % 2) * 1 + ((g / 65536) % 2) * 2 + ((g / 262144) % 2) * 4 + ((g / 8192) % 2) * 8 + ((g / 32768) % 2) * 16 + ((g / 536870912) % 2) * 32 + ((g / 4096) % 2) * 64 + ((g / 131072) % 2) * 128 + ((g / 268435456) % 2) * 256
private def extA1P9 (g : ℕ) : ℕ :=
  ((g / 4194304) % 2) * 1 + ((g / 16777216) % 2) * 2 + ((g / 67108864) % 2) * 4 + ((g / 2097152) % 2) * 8 + ((g / 8388608) % 2) * 16 + ((g / 536870912) % 2) * 32 + ((g / 1048576) % 2) * 64 + ((g / 33554432) % 2) * 128 + ((g / 268435456) % 2) * 256
private def extD1Base (g : ℕ) : ℕ :=
  ((g / 64) % 2) * 1 + ((g / 2048) % 2) * 2 + ((g / 65536) % 2) * 4 + ((g / 32) % 2) * 16 + ((g / 1024) % 2) * 32 + ((g / 16777216) % 2) * 64 + ((g / 16) % 2) * 256 + ((g / 32768) % 2) * 512 + ((g / 8388608) % 2) * 1024
private def extC1Base (g : ℕ) : ℕ :=
  ((g / 512) % 2) * 1 + ((g / 2048) % 2) * 2 + ((g / 262144) % 2) * 4 + ((g / 256) % 2) * 16 + ((g / 1024) % 2) * 32 + ((g / 67108864) % 2) * 64 + ((g / 128) % 2) * 256 + ((g / 131072) % 2) * 512 + ((g / 33554432) % 2) * 1024
private def extB1Base (g : ℕ) : ℕ :=
  ((g / 16384) % 2) * 1 + ((g / 65536) % 2) * 2 + ((g / 262144) % 2) * 4 + ((g / 8192) % 2) * 16 + ((g / 32768) % 2) * 32 + ((g / 536870912) % 2) * 64 + ((g / 4096) % 2) * 256 + ((g / 131072) % 2) * 512 + ((g / 268435456) % 2) * 1024
private def extA1Base (g : ℕ) : ℕ :=
  ((g / 4194304) % 2) * 1 + ((g / 16777216) % 2) * 2 + ((g / 67108864) % 2) * 4 + ((g / 2097152) % 2) * 16 + ((g / 8388608) % 2) * 32 + ((g / 536870912) % 2) * 64 + ((g / 1048576) % 2) * 256 + ((g / 33554432) % 2) * 512 + ((g / 268435456) % 2) * 1024
private def byC0 (k : ℕ) : List ℕ := (br k 8 (br k 4 (br k 2 (br k 1 [] [84, 126, 222, 374, 628, 636, 638, 764, 1238, 1366, 1374, 1526, 1532, 1654, 1660, 1662, 1748, 1782, 1788, 2014, 2260, 2268, 2270, 2300, 2420, 2518, 2524, 2526, 2550, 2556, 2644, 2646, 2676, 2678, 2772, 2774, 2804, 2806, 2900, 2902, 3028, 3030, 3454, 3668, 3670, 3700, 3702, 3924, 3926]) (br k 1 [69, 231, 237, 359, 621, 869, 879, 975, 997, 1095, 1223, 1231, 1255, 1613, 1639, 1647, 1735, 1743, 1767, 2029, 2125, 2253, 2255, 2285, 2375, 2413, 2415, 2509, 2511, 2541, 3047, 3141, 3143, 3149, 3151, 3173, 3175, 3181, 3183, 3397, 3405, 3429, 3437, 3653, 3655, 3685, 3687, 3909, 3941] [358, 878, 1510, 1646, 1740, 1766, 1894, 1902, 1996, 2022, 2150, 2158, 2252, 2254, 2278, 2284, 2374, 2404, 2406, 2508, 2510, 2540, 2916, 3398, 3652, 3686, 3942])) (br k 2 (br k 1 [21, 183, 189, 279, 311, 319, 439, 541, 573, 575, 701, 789, 791, 797, 799, 917, 919, 925, 927, 1175, 1559, 1597, 1599, 1693, 1695, 1725, 1813, 1821, 1941, 1949, 2205, 2333, 2359, 2367, 2455, 2463, 2487, 2837, 2839, 2965, 2967, 3135, 3221, 3231, 3253, 3517, 3767, 3861, 3989] [572, 574, 662, 670, 694, 700, 1174, 1462, 1558, 1596, 1598, 1684, 1686, 1724, 1814, 2364, 2462, 2486, 2836, 2966, 3230, 3388, 3478, 3486, 3510, 3732, 3990]) (br k 1 [815, 1453, 1805, 2727, 2823, 3215, 3341, 3591, 4005] [524, 558, 814, 1446, 1670, 1678, 1806, 1838, 1958, 2060, 2190, 2342, 2350, 2564, 2726, 2854, 3214, 3342, 3470, 3494, 3718, 4006]))) (br k 4 (br k 2 (br k 1 [81, 123, 219, 369, 371, 379, 499, 633, 1233, 1235, 1243, 1267, 1361, 1369, 1393, 1401, 1489, 1497, 1521, 1529, 1649, 1747, 1753, 1755, 1779, 1785, 1873, 1881, 2001, 2009, 2265, 2419, 2425, 2427, 2513, 2547, 2553, 2649, 2651, 2803, 2809, 3035, 3409, 3417, 3441, 3449, 3707, 3921, 3929] [986, 1522, 2000, 2808, 3024, 3194, 3440, 3696, 3930]) (br k 1 [617, 875, 1129, 1131, 1219, 1227, 1251, 1257, 1609, 1633, 1641, 1731, 1739, 1763, 1889, 2411, 2499, 2537, 2793, 2921, 2923, 3011, 3049, 3393, 3433, 3657, 3945] [874, 1216, 1250, 1506, 1640, 1768, 1898, 2016, 2018, 2240, 2280, 2402, 2530, 2792, 2922, 3040, 3048, 3136, 3178, 3426, 3688, 3946])) (br k 2 (br k 1 [307, 315, 409, 411, 435, 441, 1587, 1691, 1721, 1809, 1945, 2201, 2329, 2355, 2363, 2449, 2457, 2483, 2745, 2841, 3227, 3473, 3635, 3737, 3739, 3769, 3993] [304, 434, 560, 696, 784, 922, 1458, 1682, 1714, 1938, 2456, 2488, 2744, 2968, 3226, 3482, 3504, 3506, 3738, 3760, 3768, 3994]) (br k 1 [259, 299, 811, 1027, 1163, 1281, 1449, 1577, 1579, 1833, 2441, 2443, 2729, 2827, 2859, 2985, 3211, 3465, 3595, 3723, 3753, 4009] [0, 42, 138, 162, 168, 800, 810, 1282, 1442, 1826, 1834, 1954, 2568, 2728, 2856, 2858, 2984, 3200, 3210, 3458, 3466, 3490, 3720, 3722, 3752, 3882, 3978, 4002, 4008]))))
private def byB0C0 (k : ℕ) : List ℕ := (br k 128 (br k 64 (br k 32 (br k 16 [] (br k 8 (br k 4 (br k 2 (br k 1 [] [1366, 1374, 1526, 2014, 3454, 3926]) (br k 1 [] [1510, 1894, 1902, 2022, 3398, 3942])) (br k 2 (br k 1 [] [1462, 1814, 3478, 3486, 3510, 3990]) (br k 1 [] [1446, 1806, 1838, 1958, 3342, 3470, 3494, 4006]))) (br k 4 (br k 2 (br k 1 [] [1522, 3930]) (br k 1 [] [1506, 1898, 2018, 3426, 3946])) (br k 2 (br k 1 [] [1458, 1938, 3482, 3506, 3994]) (br k 1 [] [1282, 1442, 1826, 1834, 1954, 3458, 3466, 3490, 3882, 3978, 4002]))))) (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [1095, 1223, 1231, 1255, 1639, 1647, 1735, 1743, 1767, 3143, 3151, 3175, 3183, 3655, 3687] [])) (br k 2 (br k 1 [1175, 1559, 1599, 1695, 3135, 3231, 3767] []) (br k 1 [3215, 3591] []))) (br k 4 (br k 2 (br k 1 [1235, 1243, 1267, 1747, 1755, 1779, 3707] []) (br k 1 [1131, 1219, 1227, 1251, 1731, 1739, 1763] [])) (br k 2 (br k 1 [1587, 1691, 3227, 3635, 3739] []) (br k 1 [1027, 1163, 1579, 3211, 3595, 3723] [])))) (br k 8 (br k 4 (br k 2 (br k 1 [] [1238, 1654, 1662, 1782, 3670, 3702]) (br k 1 [] [1646, 1766, 3686])) (br k 2 (br k 1 [] [1174, 1558, 1598, 1686, 3230]) (br k 1 [] [1670, 1678, 3214, 3718]))) (br k 4 (br k 2 (br k 1 [] [3194]) (br k 1 [] [1250, 3178])) (br k 2 (br k 1 [] [1682, 1714, 3226, 3738]) (br k 1 [] [3210, 3722])))))) (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [359, 879, 975, 2375, 2415, 2511, 3047] [])) (br k 2 (br k 1 [279, 311, 319, 439, 791, 799, 919, 927, 2359, 2367, 2455, 2463, 2487, 2839, 2967] []) (br k 1 [815, 2823] []))) (br k 4 (br k 2 (br k 1 [371, 379, 499, 2419, 2427, 2547, 3035] []) (br k 1 [875, 2411, 2499, 2923, 3011] [])) (br k 2 (br k 1 [307, 315, 411, 435, 2355, 2363, 2483] []) (br k 1 [259, 299, 811, 2443, 2827, 2859] [])))) (br k 8 (br k 4 (br k 2 (br k 1 [] [374, 2518, 2526, 2550, 2902, 3030]) (br k 1 [] [358, 878, 2374, 2406, 2510])) (br k 2 (br k 1 [] [2462, 2486, 2966]) (br k 1 [] [814, 2342, 2350, 2854]))) (br k 4 (br k 2 (br k 1 [] [986]) (br k 1 [] [874, 2402, 2530, 2922])) (br k 2 (br k 1 [] [434, 922]) (br k 1 [] [810, 2858]))))) (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [231, 2255] [])) (br k 2 (br k 1 [183, 575] []) (br k 1 [2727] []))) (br k 4 (br k 2 (br k 1 [123, 219, 2651, 2803] []) []) [])) (br k 8 (br k 4 (br k 2 (br k 1 [] [126, 222, 638, 2270, 2646, 2678, 2774, 2806]) (br k 1 [] [2150, 2158, 2254, 2278])) (br k 2 (br k 1 [] [574, 662, 670, 694]) (br k 1 [] [558, 2190, 2726]))) (br k 4 [] (br k 2 [] (br k 1 [] [42, 138, 162]))))))) (br k 64 (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [2029, 3397, 3405, 3429, 3437, 3909, 3941] [])) (br k 2 (br k 1 [1813, 1821, 1941, 1949, 3517, 3861, 3989] []) (br k 1 [1453, 1805, 3341, 4005] []))) (br k 4 (br k 2 (br k 1 [1361, 1369, 1393, 1401, 1489, 1497, 1521, 1529, 1873, 1881, 2001, 2009, 3409, 3417, 3441, 3449, 3921, 3929] []) (br k 1 [1889, 3393, 3433, 3945] [])) (br k 2 (br k 1 [1809, 1945, 3473, 3993] []) (br k 1 [1281, 1449, 1833, 3465, 4009] [])))) (br k 8 (br k 4 (br k 2 (br k 1 [] [1532, 3924]) (br k 1 [] [1996])) (br k 2 (br k 1 [] [3388]) [])) (br k 4 (br k 2 (br k 1 [] [2000, 3440]) (br k 1 [] [2016])) (br k 2 (br k 1 [] [3504]) (br k 1 [] [4008]))))) (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [1613, 3141, 3149, 3173, 3181, 3653, 3685] [])) (br k 2 (br k 1 [1597, 1693, 1725, 3221, 3253] []) [])) (br k 4 (br k 2 (br k 1 [1233, 1649, 1753, 1785] []) (br k 1 [1129, 1257, 1609, 1633, 1641, 3657] [])) (br k 2 (br k 1 [1721, 3737, 3769] []) (br k 1 [1577, 3753] [])))) (br k 8 (br k 4 (br k 2 (br k 1 [] [1660, 1748, 1788, 3668, 3700]) (br k 1 [] [1740, 3652])) (br k 2 (br k 1 [] [1596, 1684, 1724, 3732]) [])) (br k 4 (br k 2 (br k 1 [] [3696]) (br k 1 [] [1216, 1640, 1768, 3136, 3688])) (br k 2 (br k 1 [] [3760, 3768]) (br k 1 [] [3200, 3720, 3752])))))) (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [869, 997, 2413, 2509, 2541] [])) (br k 2 (br k 1 [789, 797, 917, 925, 2333, 2837, 2965] []) [])) (br k 4 (br k 2 (br k 1 [369, 2425, 2513, 2553] []) (br k 1 [2537, 2921, 3049] [])) (br k 2 (br k 1 [409, 441, 2329, 2449, 2457, 2841] []) (br k 1 [2441, 2985] [])))) (br k 8 (br k 4 (br k 2 (br k 1 [] [2420, 2524, 2556, 2900, 3028]) (br k 1 [] [2404, 2508, 2540, 2916])) (br k 2 (br k 1 [] [2364, 2836]) [])) (br k 4 (br k 2 (br k 1 [] [3024]) (br k 1 [] [3040, 3048])) (br k 2 (br k 1 [] [304, 784, 2456, 2488, 2968]) (br k 1 [] [800, 2856, 2984]))))) (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [69, 237, 621, 2125, 2253, 2285] [])) (br k 2 (br k 1 [21, 189, 541, 573, 701, 2205] []) [])) (br k 4 (br k 2 (br k 1 [81, 633, 2265, 2649, 2809] []) (br k 1 [617, 2793] [])) (br k 2 (br k 1 [2201, 2745] []) (br k 1 [2729] [])))) (br k 8 (br k 4 (br k 2 (br k 1 [] [84, 628, 636, 764, 2260, 2268, 2300, 2644, 2676, 2772, 2804]) (br k 1 [] [2252, 2284])) (br k 2 (br k 1 [] [572, 700]) (br k 1 [] [524, 2060, 2564]))) (br k 4 (br k 2 (br k 1 [] [2808]) (br k 1 [] [2240, 2280, 2792])) (br k 2 (br k 1 [] [560, 696, 2744]) (br k 1 [] [0, 168, 2568, 2728]))))))))
private def byA0B0C0 (k : ℕ) : List ℕ := (br k 2048 (br k 1024 (br k 512 (br k 256 [] (br k 128 (br k 64 (br k 32 (br k 16 [] (br k 8 (br k 4 (br k 2 [] (br k 1 [] [1894, 1902, 2022, 3942])) (br k 2 [] (br k 1 [] [1838, 1958, 4006]))) (br k 4 (br k 2 [] (br k 1 [] [1898, 2018, 3946])) (br k 2 [] (br k 1 [] [1826, 1834, 1954, 3882, 4002]))))) []) (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [879, 3047] [])) (br k 2 [] (br k 1 [815] []))) (br k 4 (br k 2 [] (br k 1 [875, 2923] [])) (br k 2 [] (br k 1 [811, 2859] [])))) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [878])) (br k 2 [] (br k 1 [] [814, 2854]))) (br k 4 (br k 2 [] (br k 1 [] [874, 2922])) (br k 2 [] (br k 1 [] [810, 2858]))))) [])) (br k 64 (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [2029, 3941] [])) (br k 2 [] (br k 1 [4005] []))) (br k 4 (br k 2 [] (br k 1 [1889, 3945] [])) (br k 2 [] (br k 1 [1833, 4009] [])))) (br k 8 [] (br k 4 (br k 2 [] (br k 1 [] [2016])) (br k 2 [] (br k 1 [] [4008]))))) []) (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [869, 997] [])) []) (br k 4 (br k 2 [] (br k 1 [2921, 3049] [])) (br k 2 [] (br k 1 [2985] [])))) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [2916])) []) (br k 4 (br k 2 [] (br k 1 [] [3040, 3048])) (br k 2 [] (br k 1 [] [800, 2856, 2984]))))) [])))) (br k 256 (br k 128 (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [1599, 3767] []) [])) (br k 4 (br k 2 (br k 1 [1779, 3707] []) []) (br k 2 (br k 1 [1587, 3635] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [1654, 1662, 1782, 3702]) []) (br k 2 (br k 1 [] [1598]) [])) (br k 4 [] (br k 2 (br k 1 [] [1714]) []))))) (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [575] []) [])) (br k 4 (br k 2 (br k 1 [2803] []) []) [])) (br k 8 (br k 4 (br k 2 (br k 1 [] [638, 2678, 2806]) []) (br k 2 (br k 1 [] [574, 694]) [])) [])))) (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [1597, 1725] []) [])) (br k 4 (br k 2 (br k 1 [1649, 1785] []) []) (br k 2 (br k 1 [1721, 3769] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [1660, 1788, 3700]) []) (br k 2 (br k 1 [] [1596, 1724]) [])) (br k 4 (br k 2 (br k 1 [] [3696]) []) (br k 2 (br k 1 [] [3760, 3768]) []))))) (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [573, 701] []) [])) (br k 4 (br k 2 (br k 1 [633, 2809] []) []) (br k 2 (br k 1 [2745] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [628, 636, 764, 2676, 2804]) []) (br k 2 (br k 1 [] [572, 700]) [])) (br k 4 (br k 2 (br k 1 [] [2808]) []) (br k 2 (br k 1 [] [560, 696, 2744]) []))))))) (br k 128 (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [1639, 1647, 1767, 3687] [])) []) (br k 4 (br k 2 [] (br k 1 [1763] [])) (br k 2 [] (br k 1 [1579] [])))) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [1646, 1766, 3686])) []) []))) (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 [] (br k 1 [2727] []))) []) (br k 8 (br k 4 [] (br k 2 [] (br k 1 [] [558, 2726]))) [])))) (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [3685] [])) []) (br k 4 (br k 2 [] (br k 1 [1633, 1641] [])) (br k 2 [] (br k 1 [1577, 3753] [])))) (br k 8 [] (br k 4 (br k 2 [] (br k 1 [] [1640, 1768, 3688])) (br k 2 [] (br k 1 [] [3752])))))) (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [621] [])) []) (br k 4 (br k 2 [] (br k 1 [617, 2793] [])) (br k 2 [] (br k 1 [2729] [])))) (br k 8 [] (br k 4 (br k 2 [] (br k 1 [] [2792])) (br k 2 [] (br k 1 [] [2728])))))))))) (br k 512 (br k 256 (br k 128 (br k 64 (br k 32 (br k 16 [] (br k 8 (br k 4 (br k 2 (br k 1 [] [1526, 3454]) []) (br k 2 (br k 1 [] [1462, 3510]) [])) (br k 4 (br k 2 (br k 1 [] [1522]) []) (br k 2 (br k 1 [] [1458, 3506]) [])))) []) (br k 32 (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [311, 319, 439, 2359, 2367, 2487] []) [])) (br k 4 (br k 2 (br k 1 [371, 379, 499, 2419, 2427, 2547] []) []) (br k 2 (br k 1 [307, 315, 435, 2355, 2363, 2483] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [374, 2550]) []) (br k 2 (br k 1 [] [2486]) [])) (br k 4 [] (br k 2 (br k 1 [] [434]) [])))) [])) (br k 64 (br k 32 (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [3517] []) [])) (br k 4 (br k 2 (br k 1 [1393, 1401, 1521, 1529, 3441, 3449] []) []) [])) (br k 8 (br k 4 (br k 2 (br k 1 [] [1532]) []) (br k 2 (br k 1 [] [3388]) [])) (br k 4 (br k 2 (br k 1 [] [3440]) []) (br k 2 (br k 1 [] [3504]) [])))) []) (br k 32 (br k 16 (br k 8 [] (br k 4 (br k 2 (br k 1 [369, 2425, 2553] []) []) (br k 2 (br k 1 [441] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [2420, 2556]) []) (br k 2 (br k 1 [] [2364]) [])) (br k 4 [] (br k 2 (br k 1 [] [304, 2488]) [])))) []))) (br k 128 (br k 64 (br k 32 (br k 16 [] (br k 8 (br k 4 (br k 2 [] (br k 1 [] [1510])) (br k 2 [] (br k 1 [] [1446, 3494]))) (br k 4 (br k 2 [] (br k 1 [] [1506, 3426])) (br k 2 [] (br k 1 [] [1442, 3490]))))) []) (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [359, 2415] [])) []) (br k 4 (br k 2 [] (br k 1 [2411] [])) (br k 2 [] (br k 1 [299] [])))) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [358, 2406])) (br k 2 [] (br k 1 [] [2342, 2350]))) (br k 4 (br k 2 [] (br k 1 [] [2402, 2530])) []))) [])) (br k 64 (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [3429, 3437] [])) (br k 2 [] (br k 1 [1453] []))) (br k 4 (br k 2 [] (br k 1 [3433] [])) (br k 2 [] (br k 1 [1449] [])))) []) []) (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [2413, 2541] [])) []) (br k 4 (br k 2 [] (br k 1 [2537] [])) [])) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [2404, 2540])) []) [])) [])))) (br k 256 (br k 128 (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [3135] []) [])) (br k 4 (br k 2 (br k 1 [1267] []) []) [])) (br k 8 [] (br k 4 (br k 2 (br k 1 [] [3194]) []) [])))) (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [183] []) [])) (br k 4 (br k 2 (br k 1 [123] []) []) [])) (br k 8 (br k 4 (br k 2 (br k 1 [] [126]) []) []) [])))) (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [3253] []) [])) []) [])) (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [189] []) [])) []) (br k 8 (br k 4 (br k 2 (br k 1 [] [2300]) []) []) []))))) (br k 128 (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [1255, 3175, 3183] [])) []) (br k 4 (br k 2 [] (br k 1 [1131, 1251] [])) [])) (br k 8 [] (br k 4 (br k 2 [] (br k 1 [] [1250, 3178])) [])))) (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [231] [])) []) []) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [2150, 2158, 2278])) []) (br k 4 [] (br k 2 [] (br k 1 [] [42, 162]))))))) (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [3173, 3181] [])) []) (br k 4 (br k 2 [] (br k 1 [1129, 1257] [])) [])) [])) (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [237, 2285] [])) []) []) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [2284])) []) (br k 4 (br k 2 [] (br k 1 [] [2280])) (br k 2 [] (br k 1 [] [168]))))))))))) (br k 1024 (br k 512 (br k 256 (br k 128 (br k 64 (br k 32 (br k 16 [] (br k 8 (br k 4 (br k 2 (br k 1 [] [2014, 3926]) []) (br k 2 (br k 1 [] [1814, 3990]) [])) (br k 4 (br k 2 (br k 1 [] [3930]) []) (br k 2 (br k 1 [] [1938, 3994]) [])))) []) (br k 32 (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [791, 799, 919, 927, 2839, 2967] []) [])) (br k 4 (br k 2 (br k 1 [3035] []) []) [])) (br k 8 (br k 4 (br k 2 (br k 1 [] [2902, 3030]) []) (br k 2 (br k 1 [] [2966]) [])) (br k 4 (br k 2 (br k 1 [] [986]) []) (br k 2 (br k 1 [] [922]) [])))) [])) (br k 64 (br k 32 (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [1813, 1821, 1941, 1949, 3861, 3989] []) [])) (br k 4 (br k 2 (br k 1 [1873, 1881, 2001, 2009, 3921, 3929] []) []) (br k 2 (br k 1 [1809, 1945, 3993] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [3924]) []) []) (br k 4 (br k 2 (br k 1 [] [2000]) []) []))) []) (br k 32 (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [789, 797, 917, 925, 2837, 2965] []) [])) (br k 4 [] (br k 2 (br k 1 [2841] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [2900, 3028]) []) (br k 2 (br k 1 [] [2836]) [])) (br k 4 (br k 2 (br k 1 [] [3024]) []) (br k 2 (br k 1 [] [784, 2968]) [])))) []))) (br k 128 (br k 64 (br k 32 (br k 16 [] (br k 8 (br k 4 [] (br k 2 [] (br k 1 [] [1806]))) (br k 4 [] (br k 2 [] (br k 1 [] [3978]))))) []) (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [975] [])) (br k 2 [] (br k 1 [2823] []))) (br k 4 (br k 2 [] (br k 1 [3011] [])) (br k 2 [] (br k 1 [2827] [])))) []) [])) (br k 64 (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [3909] [])) (br k 2 [] (br k 1 [1805] []))) []) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [1996])) []) [])) []) []))) (br k 256 (br k 128 (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [1559, 1695] []) [])) (br k 4 (br k 2 (br k 1 [1747, 1755] []) []) (br k 2 (br k 1 [1691, 3739] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [3670]) []) (br k 2 (br k 1 [] [1558, 1686]) [])) (br k 4 [] (br k 2 (br k 1 [] [1682, 3738]) []))))) (br k 32 [] (br k 16 (br k 8 [] (br k 4 (br k 2 (br k 1 [2651] []) []) [])) (br k 8 (br k 4 (br k 2 (br k 1 [] [2646, 2774]) []) (br k 2 (br k 1 [] [662, 670]) [])) [])))) (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [1693] []) [])) (br k 4 (br k 2 (br k 1 [1753] []) []) (br k 2 (br k 1 [3737] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [1748, 3668]) []) (br k 2 (br k 1 [] [1684, 3732]) [])) []))) (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [541] []) [])) (br k 4 (br k 2 (br k 1 [2649] []) []) [])) (br k 8 (br k 4 (br k 2 (br k 1 [] [2644, 2772]) []) []) []))))) (br k 128 (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [1735, 1743, 3655] [])) (br k 2 [] (br k 1 [3591] []))) (br k 4 (br k 2 [] (br k 1 [1731, 1739] [])) (br k 2 [] (br k 1 [3595, 3723] [])))) (br k 8 (br k 4 [] (br k 2 [] (br k 1 [] [1670, 1678, 3718]))) (br k 4 [] (br k 2 [] (br k 1 [] [3722])))))) []) (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [1613, 3653] [])) []) (br k 4 (br k 2 [] (br k 1 [1609, 3657] [])) [])) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [1740, 3652])) []) (br k 4 [] (br k 2 [] (br k 1 [] [3720])))))) (br k 32 [] (br k 16 [] (br k 8 (br k 4 [] (br k 2 [] (br k 1 [] [524, 2564]))) (br k 4 [] (br k 2 [] (br k 1 [] [2568])))))))))) (br k 512 (br k 256 (br k 128 (br k 64 (br k 32 (br k 16 [] (br k 8 (br k 4 (br k 2 (br k 1 [] [1366, 1374]) []) (br k 2 (br k 1 [] [3478, 3486]) [])) (br k 4 [] (br k 2 (br k 1 [] [3482]) [])))) []) (br k 32 (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [279, 2455, 2463] []) [])) (br k 4 [] (br k 2 (br k 1 [411] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [2518, 2526]) []) (br k 2 (br k 1 [] [2462]) [])) [])) [])) (br k 64 (br k 32 (br k 16 (br k 8 [] (br k 4 (br k 2 (br k 1 [1361, 1369, 1489, 1497, 3409, 3417] []) []) (br k 2 (br k 1 [3473] []) []))) []) []) (br k 32 (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [2333] []) [])) (br k 4 (br k 2 (br k 1 [2513] []) []) (br k 2 (br k 1 [409, 2329, 2449, 2457] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [2524]) []) []) (br k 4 [] (br k 2 (br k 1 [] [2456]) [])))) []))) (br k 128 (br k 64 (br k 32 (br k 16 [] (br k 8 (br k 4 (br k 2 [] (br k 1 [] [3398])) (br k 2 [] (br k 1 [] [3342, 3470]))) (br k 4 [] (br k 2 [] (br k 1 [] [1282, 3458, 3466]))))) []) (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [2375, 2511] [])) []) (br k 4 (br k 2 [] (br k 1 [2499] [])) (br k 2 [] (br k 1 [259, 2443] [])))) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [2374, 2510])) []) [])) [])) (br k 64 (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [3397, 3405] [])) (br k 2 [] (br k 1 [3341] []))) (br k 4 (br k 2 [] (br k 1 [3393] [])) (br k 2 [] (br k 1 [1281, 3465] [])))) []) []) (br k 32 (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [2509] [])) []) (br k 4 [] (br k 2 [] (br k 1 [2441] [])))) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [2508])) []) [])) [])))) (br k 256 (br k 128 (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [1175, 3231] []) [])) (br k 4 (br k 2 (br k 1 [1235, 1243] []) []) (br k 2 (br k 1 [3227] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [1238]) []) (br k 2 (br k 1 [] [1174, 3230]) [])) (br k 4 [] (br k 2 (br k 1 [] [3226]) []))))) (br k 32 [] (br k 16 (br k 8 [] (br k 4 (br k 2 (br k 1 [219] []) []) [])) (br k 8 (br k 4 (br k 2 (br k 1 [] [222, 2270]) []) []) [])))) (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [3221] []) [])) (br k 4 (br k 2 (br k 1 [1233] []) []) [])) [])) (br k 32 [] (br k 16 (br k 8 (br k 4 [] (br k 2 (br k 1 [21, 2205] []) [])) (br k 4 (br k 2 (br k 1 [81, 2265] []) []) (br k 2 (br k 1 [2201] []) []))) (br k 8 (br k 4 (br k 2 (br k 1 [] [84, 2260, 2268]) []) []) []))))) (br k 128 (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [1095, 1223, 1231, 3143, 3151] [])) (br k 2 [] (br k 1 [3215] []))) (br k 4 (br k 2 [] (br k 1 [1219, 1227] [])) (br k 2 [] (br k 1 [1027, 1163, 3211] [])))) (br k 8 (br k 4 [] (br k 2 [] (br k 1 [] [3214]))) (br k 4 [] (br k 2 [] (br k 1 [] [3210])))))) (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [2255] [])) []) []) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [2254])) (br k 2 [] (br k 1 [] [2190]))) (br k 4 [] (br k 2 [] (br k 1 [] [138]))))))) (br k 64 (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [3141, 3149] [])) []) []) (br k 8 [] (br k 4 (br k 2 [] (br k 1 [] [1216, 3136])) (br k 2 [] (br k 1 [] [3200])))))) (br k 32 [] (br k 16 (br k 8 (br k 4 (br k 2 [] (br k 1 [69, 2125, 2253] [])) []) []) (br k 8 (br k 4 (br k 2 [] (br k 1 [] [2252])) (br k 2 [] (br k 1 [] [2060]))) (br k 4 (br k 2 [] (br k 1 [] [2240])) (br k 2 [] (br k 1 [] [0]))))))))))))
private def canonWordQ3 (m : ℕ) : List ℕ := (br m 2048 (br m 1024 (br m 512 (br m 256 (br m 128 (br m 64 [] (br m 32 (br m 16 [] (br m 8 (br m 4 [] (br m 2 [] (br m 1 [4, 3, 0] [3, 4, 3, 1, 0]))) (br m 4 (br m 2 (br m 1 [] [4, 3, 2, 0]) (br m 1 [4, 3, 0] [])) (br m 2 (br m 1 [] [3, 4, 3, 0]) [])))) (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [] [3, 4, 3, 0]) (br m 1 [4, 3, 0] []))) (br m 4 (br m 2 (br m 1 [] [4, 3, 1]) (br m 1 [3, 4, 3, 2] [])) [])) (br m 8 (br m 4 [] (br m 2 (br m 1 [] [4, 3, 1, 0]) [])) [])))) (br m 64 (br m 32 (br m 16 [] (br m 8 (br m 4 [] (br m 2 (br m 1 [] [3, 4, 3, 2, 0]) (br m 1 [4, 3, 2] []))) (br m 4 (br m 2 (br m 1 [] [4, 3]) (br m 1 [3, 4, 3] [])) []))) (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [] [4, 3]) (br m 1 [4, 3, 2] []))) (br m 4 (br m 2 (br m 1 [] [4, 3]) (br m 1 [] [3, 4, 3, 1])) (br m 2 [] (br m 1 [3, 4, 3] [])))) (br m 8 [] (br m 4 (br m 2 [] (br m 1 [4, 3, 1] [])) [])))) (br m 32 (br m 16 [] (br m 8 (br m 4 [] (br m 2 (br m 1 [] [4, 3, 0]) [])) [])) (br m 16 (br m 8 [] (br m 4 (br m 2 [] (br m 1 [4, 3] [])) [])) [])))) (br m 128 (br m 64 [] (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 4, 2, 0] [3, 4, 2, 1, 0]))) (br m 4 (br m 2 (br m 1 [2, 1, 0] []) []) (br m 2 [] (br m 1 [] [3, 4, 2, 1, 0])))) (br m 8 (br m 4 [] (br m 2 [] (br m 1 [4, 3, 1, 0] [3, 4, 3, 2, 1, 0]))) [])) (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [4, 2, 0] [3, 4, 3, 1, 0]) (br m 1 [4, 3, 2, 1] []))) (br m 4 (br m 2 [] (br m 1 [] [3, 4, 3, 2, 1])) [])) (br m 8 (br m 4 [] (br m 2 (br m 1 [4, 2, 1, 0] [4, 3, 2, 1, 0]) (br m 1 [] [4, 3, 2, 1, 0]))) (br m 4 (br m 2 (br m 1 [] [4, 3, 2, 1, 0]) []) []))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [1, 0] []) [])) (br m 4 (br m 2 (br m 1 [] [3, 4, 3]) (br m 1 [] [3, 4, 2, 0])) (br m 2 [] (br m 1 [] [3, 4, 2, 0])))) (br m 8 (br m 4 [] (br m 2 [] (br m 1 [] [3, 4, 3, 2, 1, 0]))) (br m 4 (br m 2 (br m 1 [4, 3] [4, 3, 2, 1, 0]) (br m 1 [3, 4, 3, 1] [])) []))) (br m 16 (br m 8 [] (br m 4 (br m 2 (br m 1 [] [4, 3, 1]) (br m 1 [] [3, 4, 3, 2, 1])) [])) (br m 8 (br m 4 [] (br m 2 [] (br m 1 [4, 3, 2, 1] []))) (br m 4 (br m 2 (br m 1 [4, 2, 0] []) [4, 3, 2, 1]) [])))) (br m 32 (br m 16 (br m 8 [] (br m 4 [] (br m 2 (br m 1 [4, 2] []) []))) []) (br m 16 [] (br m 8 (br m 4 [] (br m 2 (br m 1 [4, 2, 1, 0] []) [])) (br m 4 (br m 2 (br m 1 [4, 2, 0] []) []) []))))))) (br m 256 (br m 128 (br m 64 [] (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [2, 0] [])) []) (br m 4 (br m 2 (br m 1 [] [3, 4, 2]) []) (br m 2 (br m 1 [] [3, 4, 3, 0]) (br m 1 [] [3, 4, 3, 0])))) (br m 8 [] (br m 4 (br m 2 (br m 1 [] [4, 3, 2, 1, 0]) []) (br m 2 (br m 1 [] [3, 4, 3, 2, 0]) [])))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [] [4, 0]) []) (br m 2 (br m 1 [] [3, 4, 3, 0]) [])) (br m 4 (br m 2 (br m 1 [] [4, 3, 1]) []) (br m 2 [] (br m 1 [3, 4, 3, 2] [])))) (br m 8 (br m 4 (br m 2 (br m 1 [] [4, 1, 0]) []) (br m 2 (br m 1 [] [4, 3, 1, 0]) (br m 1 [4, 3, 1, 0] []))) (br m 4 [] (br m 2 (br m 1 [] [4, 3, 1, 0]) [])))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [] [0]) []) (br m 2 [] (br m 1 [3, 4, 2, 1] []))) (br m 4 [] (br m 2 [] [3, 4, 2]))) (br m 8 (br m 4 (br m 2 [] (br m 1 [4, 1, 0] [])) (br m 2 [] (br m 1 [4, 3, 1, 0] []))) (br m 4 (br m 2 [] (br m 1 [3, 4, 3] [])) (br m 2 (br m 1 [] [3, 4, 3, 2, 0]) [])))) (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [4, 3, 2, 1] []))) (br m 4 [] (br m 2 [] (br m 1 [3, 4, 3, 2] [])))) (br m 8 (br m 4 (br m 2 [] (br m 1 [4, 0] [])) []) (br m 4 (br m 2 (br m 1 [] [4, 3, 1]) (br m 1 [4, 3, 1] [])) (br m 2 [] (br m 1 [4, 3, 1] [])))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [] [4])) []) []) []) (br m 16 [] (br m 8 (br m 4 (br m 2 (br m 1 [] [4, 1, 0]) (br m 1 [4, 0] [])) []) []))))) (br m 128 (br m 64 [] (br m 32 (br m 16 (br m 8 [] (br m 4 (br m 2 [] (br m 1 [2, 0] [])) [])) []) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [0] [1, 0]) []) (br m 2 [0] [])) (br m 4 (br m 2 [] (br m 1 [0] [])) [])) (br m 8 (br m 4 (br m 2 (br m 1 [4, 1, 0] [4, 2, 1, 0]) []) (br m 2 [4, 1, 0] [])) (br m 4 [] (br m 2 [] (br m 1 [] [3, 4, 3, 2, 0]))))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [] [0]) [])) []) (br m 8 (br m 4 (br m 2 (br m 1 [2, 0] []) (br m 1 [2, 1, 0] [])) (br m 2 (br m 1 [] [2, 0]) [])) (br m 4 (br m 2 (br m 1 [2, 0] []) (br m 1 [2, 0] [])) []))) (br m 16 [] (br m 8 (br m 4 (br m 2 (br m 1 [4, 0] []) (br m 1 [4, 2, 0] [])) []) (br m 4 (br m 2 (br m 1 [4, 0] []) (br m 1 [4, 0] [])) (br m 2 [] (br m 1 [] [3, 4, 3, 2])))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [0] []) []) []) []) []) []))))) (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 [] (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 4, 0] [3, 4, 1, 0]))) (br m 4 (br m 2 (br m 1 [3, 0] []) []) (br m 2 [] (br m 1 [] [3, 4, 1, 0]))))) (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [1] []) [])) (br m 4 (br m 2 (br m 1 [] [3, 4, 1, 0]) (br m 1 [] [3, 4, 0])) (br m 2 [] (br m 1 [] [3, 4, 0])))) (br m 8 [] (br m 4 [] (br m 2 (br m 1 [3, 4] []) []))))) (br m 32 (br m 16 [] (br m 8 (br m 4 [] (br m 2 [] (br m 1 [4, 3, 0] [3, 4, 3, 1, 0]))) [])) (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [] [3, 4, 3, 1, 0]))) (br m 4 (br m 2 (br m 1 [4, 2, 1] [4, 3, 2, 0]) (br m 1 [3, 4, 3, 2, 1] [])) [])) []))) (br m 64 (br m 32 (br m 16 [] (br m 8 (br m 4 [] (br m 2 (br m 1 [4, 2] [3, 4, 3, 2, 1, 0]) (br m 1 [4, 3, 2] []))) (br m 4 (br m 2 [] (br m 1 [] [3, 4, 3, 1])) []))) (br m 16 (br m 8 [] (br m 4 (br m 2 (br m 1 [] [4, 3]) (br m 1 [] [3, 4, 3, 1])) [])) [])) (br m 32 (br m 16 [] (br m 8 (br m 4 [] (br m 2 (br m 1 [4, 3, 0] [4, 3, 2, 0]) (br m 1 [] [4, 3, 2, 0]))) (br m 4 (br m 2 (br m 1 [] [4, 3, 2, 0]) []) []))) (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [4, 3, 2] []))) (br m 4 (br m 2 (br m 1 [4, 2] []) [4, 3, 2]) [])) (br m 8 (br m 4 [] (br m 2 (br m 1 [4, 3, 0] []) [])) (br m 4 (br m 2 (br m 1 [4, 2] []) []) [])))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 0] [3, 4, 1, 0]))) (br m 4 (br m 2 (br m 1 [] [3, 2, 0]) (br m 1 [] [3, 4, 0])) (br m 2 (br m 1 [3, 0] []) []))) (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 1, 0] [3, 4, 2, 1, 0]))) [])) (br m 16 (br m 8 [] (br m 4 (br m 2 (br m 1 [] [3, 2, 1, 0]) (br m 1 [] [3, 4, 2, 0])) [])) [])) (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 0] [3, 4, 1, 0]))) []) (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 0] [3, 4, 1, 0]))) (br m 4 (br m 2 (br m 1 [3, 0] [3, 2, 0]) []) []))) [])) (br m 64 (br m 32 (br m 16 (br m 8 [] (br m 4 (br m 2 (br m 1 [] [3, 2, 0]) (br m 1 [] [3, 4, 0])) [])) []) (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [4, 3] []) (br m 1 [3, 0] []))) (br m 4 (br m 2 (br m 1 [] [4, 3]) (br m 1 [] [3, 4, 0])) [])) [])) (br m 32 [] (br m 16 [] (br m 8 (br m 4 [] (br m 2 [] (br m 1 [] [4, 3, 2, 0]))) (br m 4 (br m 2 [] (br m 1 [] [4, 3, 2])) []))))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [] [3, 4, 0])) (br m 2 [] (br m 1 [3, 0] []))) (br m 4 (br m 2 (br m 1 [] [3, 1]) []) (br m 2 (br m 1 [3, 4, 2] []) []))) (br m 8 (br m 4 (br m 2 [] (br m 1 [2, 0] [3, 4, 1, 0])) (br m 2 [] (br m 1 [3, 2, 1] []))) (br m 4 [] (br m 2 (br m 1 [] [3, 4, 2, 1]) [])))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [] [0]) (br m 1 [] [3, 4, 0])) []) (br m 4 (br m 2 (br m 1 [] [3, 1]) []) (br m 2 [] (br m 1 [3, 4, 2] [])))) (br m 8 (br m 4 (br m 2 (br m 1 [4, 0] [4, 1, 0]) [4, 0]) []) (br m 4 [] (br m 2 (br m 1 [4, 0] []) []))))) (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [] [3, 4, 1, 0]))) (br m 4 (br m 2 (br m 1 [2, 1] [3, 2, 0]) []) (br m 2 (br m 1 [3, 4, 2, 1] []) []))) []) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [0] [2, 1]) []) (br m 2 [] (br m 1 [0] [3, 4, 1, 0]))) (br m 4 (br m 2 (br m 1 [0] []) []) (br m 2 [] (br m 1 [3, 4, 2] [])))) (br m 8 (br m 4 [] (br m 2 (br m 1 [4, 1, 0] []) (br m 1 [4, 1, 0] []))) [])))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [1] []) (br m 1 [3, 0] []))) (br m 4 (br m 2 [] (br m 1 [] [3, 4, 0])) (br m 2 (br m 1 [3, 4, 2] []) []))) (br m 8 (br m 4 (br m 2 (br m 1 [1] []) (br m 1 [1] [])) (br m 2 (br m 1 [2, 0] []) [])) (br m 4 (br m 2 (br m 1 [] [1]) (br m 1 [] [3, 4, 0])) (br m 2 (br m 1 [] [3, 4, 2, 1]) [])))) (br m 16 [] (br m 8 [] (br m 4 (br m 2 [4, 0] []) [])))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [4, 2] []) (br m 1 [] [4, 2])) (br m 2 (br m 1 [4, 2, 1] []) [])) (br m 4 (br m 2 (br m 1 [4, 2] []) []) (br m 2 (br m 1 [4, 2] []) []))) (br m 8 (br m 4 (br m 2 (br m 1 [] [4, 2, 1]) []) []) (br m 4 (br m 2 (br m 1 [] [4, 2, 1]) []) []))) (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [4, 2] [])) (br m 2 [] (br m 1 [4, 2] []))) []) [])))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [] [3, 1, 0])) []) []) (br m 8 (br m 4 (br m 2 [] (br m 1 [2, 1, 0] [3, 2, 1, 0])) (br m 2 [] (br m 1 [] [3, 2, 1, 0]))) (br m 4 (br m 2 (br m 1 [] [3, 2, 1, 0]) []) []))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [] [1, 0]) (br m 1 [] [3, 1, 0])) (br m 2 [] (br m 1 [3, 1, 0] []))) (br m 4 (br m 2 [] (br m 1 [] [3, 1, 0])) [])) (br m 8 (br m 4 (br m 2 (br m 1 [1, 0] [2, 1, 0]) [1, 0]) []) (br m 4 [] (br m 2 [] (br m 1 [] [3, 4, 2, 0])))))) (br m 32 [] (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [1, 0] [])) (br m 2 [] (br m 1 [1, 0] []))) []) (br m 8 (br m 4 (br m 2 (br m 1 [] [2, 1, 0]) []) []) [])))) (br m 64 (br m 32 (br m 16 [] (br m 8 (br m 4 (br m 2 (br m 1 [] [2, 1, 0]) []) []) (br m 4 (br m 2 (br m 1 [] [2, 1, 0]) []) []))) (br m 16 [] (br m 8 (br m 4 (br m 2 [] (br m 1 [1, 0] [])) []) []))) (br m 32 [] (br m 16 [] (br m 8 (br m 4 (br m 2 [] (br m 1 [] [4, 2, 0])) []) [])))))))) (br m 1024 (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 [] (br m 8 (br m 4 (br m 2 [] (br m 1 [2] [])) []) (br m 4 (br m 2 (br m 1 [] [3, 4]) []) (br m 2 (br m 1 [] [3, 4, 1]) (br m 1 [] [3, 4, 1]))))) (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 4, 1] []))) (br m 4 [] (br m 2 [] [3, 4]))) (br m 8 (br m 4 (br m 2 [] (br m 1 [] [4, 0])) []) []))) (br m 32 (br m 16 [] (br m 8 [] (br m 4 (br m 2 (br m 1 [] [4, 3, 2, 0]) []) (br m 2 (br m 1 [] [3, 4, 3, 0]) [])))) (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [4, 1] [])) (br m 2 [] (br m 1 [4, 3, 0] []))) (br m 4 (br m 2 [] (br m 1 [3, 4, 3, 2] [])) (br m 2 (br m 1 [] [3, 4, 3, 0]) []))) []))) (br m 64 (br m 32 (br m 16 [] (br m 8 (br m 4 (br m 2 (br m 1 [] [4]) []) (br m 2 (br m 1 [] [3, 4, 3, 2, 0]) [])) (br m 4 (br m 2 (br m 1 [] [4, 3]) []) (br m 2 [] (br m 1 [3, 4, 3] []))))) (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [4, 3, 2] []))) (br m 4 [] (br m 2 [] (br m 1 [3, 4, 3] [])))) [])) (br m 32 (br m 16 [] (br m 8 (br m 4 (br m 2 (br m 1 [] [4, 1]) []) (br m 2 (br m 1 [] [4, 3, 0]) (br m 1 [4, 3, 0] []))) (br m 4 [] (br m 2 (br m 1 [] [4, 3, 0]) [])))) (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [4] [])) []) (br m 4 (br m 2 (br m 1 [] [4, 3]) (br m 1 [4, 3] [])) (br m 2 [] (br m 1 [4, 3] [])))) (br m 8 (br m 4 (br m 2 (br m 1 [] [4, 1]) (br m 1 [4] [])) []) []))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [] [3, 4, 2, 0])) (br m 2 [] (br m 1 [3, 2] []))) (br m 4 (br m 2 (br m 1 [] [3]) []) (br m 2 (br m 1 [3, 4] []) []))) (br m 8 (br m 4 [] (br m 2 [] (br m 1 [] [3, 4, 2, 1, 0]))) (br m 4 (br m 2 (br m 1 [3] [3, 2, 1, 0]) []) (br m 2 (br m 1 [3, 4, 1] []) [])))) (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [1, 0] []) (br m 1 [3, 1, 0] []))) (br m 4 (br m 2 [] (br m 1 [] [3, 4, 2, 0])) (br m 2 (br m 1 [3, 4] []) []))) (br m 8 (br m 4 (br m 2 (br m 1 [4, 2, 0] []) (br m 1 [] [4, 2, 0])) (br m 2 (br m 1 [4, 2, 1, 0] []) [])) (br m 4 (br m 2 (br m 1 [4, 2, 0] []) []) (br m 2 (br m 1 [3, 4] []) []))))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [2] [3, 4, 2, 1, 0])) (br m 2 [] (br m 1 [3, 2] []))) (br m 4 [] (br m 2 (br m 1 [] [3, 4, 1]) []))) []) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [2] []) (br m 1 [1, 0] [])) (br m 2 (br m 1 [2] []) [])) (br m 4 (br m 2 (br m 1 [] [2]) (br m 1 [] [3, 4, 2, 0])) (br m 2 (br m 1 [] [3, 4, 1]) []))) (br m 8 (br m 4 (br m 2 (br m 1 [] [4, 2, 1, 0]) []) []) (br m 4 (br m 2 (br m 1 [] [4, 2, 1, 0]) []) []))))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [] [3, 4, 2, 0])) []) (br m 4 (br m 2 (br m 1 [] [3]) []) (br m 2 [] (br m 1 [3, 4] [])))) (br m 8 (br m 4 (br m 2 (br m 1 [] [2, 1, 0]) []) (br m 2 [] (br m 1 [] [3, 4, 2, 1, 0]))) (br m 4 [] (br m 2 [] (br m 1 [3, 4] []))))) (br m 16 [] (br m 8 (br m 4 (br m 2 [] (br m 1 [4, 2, 0] [])) (br m 2 [] (br m 1 [4, 2, 0] []))) []))) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [4] [4, 1]) [4]) []) (br m 4 [] (br m 2 (br m 1 [4] []) []))) (br m 8 (br m 4 [] (br m 2 (br m 1 [4, 1] []) (br m 1 [4, 1] []))) [])) (br m 16 (br m 8 [] (br m 4 (br m 2 [4] []) [])) []))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [] [3])) (br m 2 [] (br m 1 [3, 2] []))) (br m 4 (br m 2 (br m 1 [] [3]) []) (br m 2 (br m 1 [] [3, 4, 1]) (br m 1 [3, 4] [])))) (br m 8 [] (br m 4 (br m 2 (br m 1 [] [3, 1]) []) (br m 2 (br m 1 [] [3, 4, 2, 1]) [])))) (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 2, 1] []))) (br m 4 [] (br m 2 [] (br m 1 [3, 4, 2] [])))) [])) (br m 32 (br m 16 (br m 8 [] (br m 4 (br m 2 (br m 1 [] [3]) []) (br m 2 (br m 1 [] [3, 4, 1]) []))) (br m 8 (br m 4 (br m 2 [] (br m 1 [3] [])) (br m 2 [] (br m 1 [3, 2] []))) (br m 4 (br m 2 (br m 1 [] [3]) []) (br m 2 (br m 1 [] [3, 4, 1]) [])))) [])) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 2] []))) (br m 4 [] (br m 2 [] (br m 1 [3, 4] [])))) []) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [] [3, 2]) []) (br m 2 [] (br m 1 [3, 2] []))) (br m 4 (br m 2 (br m 1 [] [3]) []) (br m 2 [] (br m 1 [3, 4] [])))) [])) (br m 32 [] (br m 16 [] (br m 8 [] (br m 4 [] (br m 2 (br m 1 [] [4, 3, 0]) (br m 1 [4, 3] [])))))))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 [] (br m 4 [] (br m 2 (br m 1 [3, 1] []) []))) (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 2, 1] []))) (br m 4 (br m 2 (br m 1 [2, 0] []) []) (br m 2 [3, 2, 1] [])))) (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [0] []) [])) (br m 4 (br m 2 (br m 1 [] [3, 1]) []) (br m 2 (br m 1 [3, 1] []) (br m 1 [3, 1] [])))) (br m 8 (br m 4 (br m 2 (br m 1 [0] []) []) (br m 2 (br m 1 [2, 0] []) [])) (br m 4 (br m 2 (br m 1 [0] []) []) (br m 2 (br m 1 [0] []) (br m 1 [] [3, 4, 2])))))) (br m 32 [] (br m 16 (br m 8 [] (br m 4 (br m 2 [0] []) [])) (br m 8 (br m 4 [] (br m 2 (br m 1 [2, 0] []) [])) [])))) (br m 64 (br m 32 (br m 16 [] (br m 8 (br m 4 [] (br m 2 (br m 1 [2, 0] []) (br m 1 [2, 0] []))) [])) (br m 16 [] (br m 8 [] (br m 4 (br m 2 (br m 1 [0] []) []) [])))) (br m 32 [] (br m 16 [] (br m 8 [] (br m 4 [] (br m 2 (br m 1 [4, 0] []) []))))))))) (br m 512 (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 [] (br m 8 [] (br m 4 (br m 2 [] (br m 1 [2] [])) []))) []) (br m 32 [] (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [2] []) (br m 1 [2, 1] [])) (br m 2 (br m 1 [] [2]) [])) (br m 4 (br m 2 (br m 1 [2] []) (br m 1 [2] [])) [])) []))) (br m 64 (br m 32 (br m 16 [] (br m 8 (br m 4 (br m 2 (br m 1 [] [1]) []) []) [])) []) (br m 32 (br m 16 [] (br m 8 (br m 4 (br m 2 (br m 1 [4, 1] [4, 2, 1]) []) (br m 2 [4, 1] [])) (br m 4 [] (br m 2 [] (br m 1 [] [3, 4, 3, 0]))))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [4] []) (br m 1 [4, 2] [])) []) (br m 4 (br m 2 (br m 1 [4] []) (br m 1 [4] [])) (br m 2 [] (br m 1 [] [3, 4, 3])))) [])))) (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [] [3, 0])) []) []) []) []) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [3, 0] [3, 2, 0])) (br m 2 [] (br m 1 [] [3, 2, 0]))) (br m 4 (br m 2 (br m 1 [] [3, 2, 0]) []) [])) []) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [] [2, 1]) []) []) (br m 4 (br m 2 (br m 1 [] [2, 1]) []) [])) []))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [] [1]) (br m 1 [] [3, 0])) (br m 2 [] (br m 1 [3, 0] []))) (br m 4 (br m 2 [] (br m 1 [] [3, 0])) [])) (br m 8 (br m 4 (br m 2 [] (br m 1 [1] [])) (br m 2 [] (br m 1 [1] []))) [])) []) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [1] [2, 1]) [1]) []) (br m 4 [] (br m 2 [] (br m 1 [] [3, 4, 0])))) (br m 8 (br m 4 (br m 2 (br m 1 [] [2, 1]) []) []) [])) (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [1] [])) []) []) (br m 8 (br m 4 (br m 2 [] (br m 1 [] [4, 2])) []) [])))))) (br m 256 (br m 128 (br m 64 (br m 32 (br m 16 (br m 8 [] (br m 4 [] (br m 2 (br m 1 [3] []) []))) []) []) (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 [] (br m 1 [3, 2] []))) (br m 4 (br m 2 (br m 1 [2] []) []) (br m 2 [3, 2] []))) []) (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [2] []) (br m 1 [2] []))) []) []))) (br m 64 (br m 32 (br m 16 (br m 8 [] (br m 4 (br m 2 (br m 1 [] [3]) []) (br m 2 (br m 1 [3] []) (br m 1 [3] [])))) []) []) (br m 32 (br m 16 (br m 8 (br m 4 [] (br m 2 (br m 1 [2] []) [])) (br m 4 [] (br m 2 [] (br m 1 [] [3, 4])))) (br m 8 (br m 4 [] (br m 2 (br m 1 [2] []) [])) [])) (br m 16 [] (br m 8 [] (br m 4 [] (br m 2 (br m 1 [4] []) []))))))) (br m 128 (br m 64 (br m 32 (br m 16 [] (br m 8 (br m 4 (br m 2 [] (br m 1 [2, 1, 0] [])) []) (br m 4 (br m 2 (br m 1 [2, 0] []) []) []))) (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [] [1, 0]) []) (br m 2 (br m 1 [0] []) [])) []) [])) (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 [] (br m 1 [3, 0] [])) []) (br m 4 (br m 2 (br m 1 [2] []) []) [])) (br m 8 (br m 4 [] (br m 2 [] (br m 1 [] [3, 2, 0]))) (br m 4 [] (br m 2 (br m 1 [] [3, 2]) [])))) (br m 16 [] (br m 8 (br m 4 [] (br m 2 (br m 1 [] [2, 0]) [])) [])))) (br m 64 (br m 32 (br m 16 (br m 8 (br m 4 (br m 2 (br m 1 [] [1]) []) []) []) []) (br m 16 (br m 8 [] (br m 4 (br m 2 [] (br m 1 [] [3, 0])) (br m 2 [] (br m 1 [3] [])))) (br m 8 [] (br m 4 (br m 2 [] (br m 1 [0] [])) [])))) (br m 32 (br m 16 [] (br m 8 (br m 4 [] (br m 2 (br m 1 [] [2]) [])) [])) [])))))))
private def applyWordQ3 (w : List ℕ) (m : ℕ) : ℕ :=
  w.foldl (fun acc g => match g with
    | 0 => d4FlipA acc | 1 => d4FlipB acc | 2 => re21 acc | 3 => d4SwapAB acc | _ => re10 acc) m
private def isTightRep (m : ℕ) : Bool :=
  [986, 975, 2014, 869, 279, 1647, 879, 358, 1662, 0, 307, 319, 311, 123, 1641, 1639, 874, 379, 21, 875, 359].contains m
private def q2SosFaces (ma0 ma1 mb0 mb1 mc0 mc1 md0 md1 : ℕ) : ℤ :=
  wDot (getW (md0)) (getW (mc0)) +
  wDot (getW (md1)) (getW (re21 mc0)) +
  wDot (getW (re21 md0)) (getW (mc1)) +
  wDot (getW (re21 md1)) (getW (re21 mc1)) +
  wDot (getW (re10 md0)) (getW (mb0)) +
  wDot (getW (re10 md1)) (getW (re21 mb0)) +
  wDot (getW (re11 md0)) (getW (mb1)) +
  wDot (getW (re11 md1)) (getW (re21 mb1)) +
  wDot (getW (re10 mc0)) (getW (re10 mb0)) +
  wDot (getW (re10 mc1)) (getW (re11 mb0)) +
  wDot (getW (re11 mc0)) (getW (re10 mb1)) +
  wDot (getW (re11 mc1)) (getW (re11 mb1)) +
  wDot (getW (re00 md0)) (getW (ma0)) +
  wDot (getW (re00 md1)) (getW (re21 ma0)) +
  wDot (getW (re01 md0)) (getW (ma1)) +
  wDot (getW (re01 md1)) (getW (re21 ma1)) +
  wDot (getW (re00 mc0)) (getW (re10 ma0)) +
  wDot (getW (re00 mc1)) (getW (re11 ma0)) +
  wDot (getW (re01 mc0)) (getW (re10 ma1)) +
  wDot (getW (re01 mc1)) (getW (re11 ma1)) +
  wDot (getW (re00 mb0)) (getW (re00 ma0)) +
  wDot (getW (re00 mb1)) (getW (re01 ma0)) +
  wDot (getW (re01 mb0)) (getW (re00 ma1)) +
  wDot (getW (re01 mb1)) (getW (re01 ma1))

private def scoreQ4Faces (ma0 ma1 mb0 mb1 mc0 mc1 md0 md1 : ℕ) : ℤ :=
  getScoreQ3 ma0 + getScoreQ3 ma1 + getScoreQ3 mb0 + getScoreQ3 mb1 +
  getScoreQ3 mc0 + getScoreQ3 mc1 + getScoreQ3 md0 + getScoreQ3 md1 +
  q2SosFaces ma0 ma1 mb0 mb1 mc0 mc1 md0 md1

private def checkBit4 (ma0 mb0 mc0 md0 a1b b1b c1b d1b b0 b1 b2 b3 : ℕ) : Bool :=
  let mc1 := c1b + b0 * 8 + b1 * 128 + b3 * 2048
  if isTight mc1 then
    let mb1 := b1b + b0 * 8 + b2 * 128 + b3 * 2048
    if isTight mb1 then
      let ma1 := a1b + b1 * 8 + b2 * 128 + b3 * 2048
      if isTight ma1 then
        let md1 := d1b + b0 * 8 + b1 * 128 + b2 * 2048
        decide (scoreQ4Faces ma0 ma1 mb0 mb1 mc0 mc1 md0 md1 ≤ 52357504200)
      else true
    else true
  else true

private def checkTightForList (md0 : ℕ) (mc0s : List ℕ) : Bool :=
  let b1 := embD0 md0
  let ac := faceB0 md0
  let bc := faceA0 md0
  mc0s.all fun mc0 =>
    let b2 := b1 + embC0New mc0
    let ad := faceB0 mc0
    let bd := faceA0 mc0
    (byB0C0 (ad * 16 + ac)).all fun mb0 =>
      let b3 := b2 + embB0New mb0
      let cd := faceA0 mb0
      (byA0B0C0 (cd * 256 + bd * 16 + bc)).all fun ma0 =>
        let b4 := b3 + embA0New ma0
        let d1p := extD1P9 b4
        if isValidP9 d1p && isValidP9 (extC1P9 b4) &&
           isValidP9 (extB1P9 b4) && isValidP9 (extA1P9 b4) then
          let d1b := extD1Base b4
          let c1b := extC1Base b4
          let b1b := extB1Base b4
          let a1b := extA1Base b4
          (p9ToBits3 d1p).all fun b012 =>
            let b0 := b012 % 2
            let b1 := (b012 / 2) % 2
            let b2 := (b012 / 4) % 2
            checkBit4 ma0 mb0 mc0 md0 a1b b1b c1b d1b b0 b1 b2 0 &&
            checkBit4 ma0 mb0 mc0 md0 a1b b1b c1b d1b b0 b1 b2 1
        else true

private def checkTightFor (md0 : ℕ) : Bool :=
  checkTightForList md0 (byC0 (faceC0 md0))

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, p => p base
  | k + 1, base, p => allPow2 k base p && allPow2 k (base + 2 ^ k) p

private lemma allPow2_spec : ∀ (k base : ℕ) (p : ℕ → Bool),
    allPow2 k base p = true → ∀ m, base ≤ m → m < base + 2 ^ k → p m = true := by
  intro k
  induction k with
  | zero =>
    intro base p hp m h1 h2
    have hm : m = base := by omega
    subst hm; exact hp
  | succ k ih =>
    intro base p hp m h1 h2
    simp only [allPow2, Bool.and_eq_true] at hp
    by_cases hlt : m < base + 2 ^ k
    · exact ih base p hp.1 m h1 hlt
    · exact ih (base + 2 ^ k) p hp.2 m (by omega) (by rw [pow_succ] at h2; omega)

private lemma all4096_of_quarters (p : ℕ → Bool)
    (h0 : allPow2 10 0 p = true) (h1 : allPow2 10 1024 p = true)
    (h2 : allPow2 10 2048 p = true) (h3 : allPow2 10 3072 p = true) :
    ∀ m < 4096, p m = true := by
  intro m hm
  by_cases c1 : m < 1024
  · exact allPow2_spec 10 0 p h0 m (by omega) (by omega)
  · by_cases c2 : m < 2048
    · exact allPow2_spec 10 1024 p h1 m (by omega) (by omega)
    · by_cases c3 : m < 3072
      · exact allPow2_spec 10 2048 p h2 m (by omega) (by omega)
      · exact allPow2_spec 10 3072 p h3 m (by omega) (by omega)

private theorem q4_cert_scoreQ3_tight :
    allPow2 12 0 (fun m => !isTight m || decide (getScoreQ3 m = scoreQ3Exact m)) = true := by decide

private def pScoreQ3Bounds (m : ℕ) : Bool :=
  !isC4FreeQ3 m || (decide (scoreQ3Exact m ≤ 6563955920) && (isTight m || decide (scoreQ3Exact m ≤ 6230197388)))
private theorem q4_cert_scoreQ3_bounds_0 : allPow2 10 0 pScoreQ3Bounds = true := by decide
private theorem q4_cert_scoreQ3_bounds_1 : allPow2 10 1024 pScoreQ3Bounds = true := by decide
private theorem q4_cert_scoreQ3_bounds_2 : allPow2 10 2048 pScoreQ3Bounds = true := by decide
private theorem q4_cert_scoreQ3_bounds_3 : allPow2 10 3072 pScoreQ3Bounds = true := by decide

private theorem q4_cert_W_props :
    allPow2 12 0 (fun m =>
      (isTight m || decide (getW m = wZero)) &&
      (!isTight m || decide ((getW m).wt = wtQ2 (faceC0 m))) &&
      decide (0 ≤ (getW m).wt) &&
      decide (wDot (getW m) (getW m) ≤ 10016848)) = true := by decide

private def pTightInv (m : ℕ) : Bool :=
  (isTight (d4FlipA m) == isTight m) && (isTight (d4FlipB m) == isTight m) &&
  (isTight (d4SwapAB m) == isTight m) && (isTight (re21 m) == isTight m) &&
  (isTight (re10 m) == isTight m) && (isTight (re11 m) == isTight m) &&
  (isTight (re00 m) == isTight m) && (isTight (re01 m) == isTight m)
private theorem q4_cert_tight_inv_0 : allPow2 10 0 pTightInv = true := by decide
private theorem q4_cert_tight_inv_1 : allPow2 10 1024 pTightInv = true := by decide
private theorem q4_cert_tight_inv_2 : allPow2 10 2048 pTightInv = true := by decide
private theorem q4_cert_tight_inv_3 : allPow2 10 3072 pTightInv = true := by decide

private theorem q4_cert_score_inv :
    allPow2 12 0 (fun m =>
      !isTight m ||
      (decide (getScoreQ3 (d4FlipA m) = getScoreQ3 m) &&
       decide (getScoreQ3 (d4FlipB m) = getScoreQ3 m) &&
       decide (getScoreQ3 (d4SwapAB m) = getScoreQ3 m) &&
       decide (getScoreQ3 (re21 m) = getScoreQ3 m) &&
       decide (getScoreQ3 (re10 m) = getScoreQ3 m))) = true := by decide

private theorem q4_cert_W_d4_inv :
    allPow2 12 0 (fun m =>
      !isTight m ||
      (decide (getW (d4FlipA m) = actWFlipA (faceC0 m) (getW m)) &&
       decide (getW (d4FlipB m) = actWFlipB (faceC0 m) (getW m)) &&
       decide (getW (d4SwapAB m) = actWSwapAB (faceC0 m) (getW m)))) = true := by decide

private theorem q4_cert_mem_lists :
    allPow2 12 0 (fun m =>
      !isTight m ||
      ((byC0 (faceC0 m)).contains m &&
       (byB0C0 (faceB0 m * 16 + faceC0 m)).contains m &&
       (byA0B0C0 (faceA0 m * 256 + faceB0 m * 16 + faceC0 m)).contains m &&
       isValidP9 (toP9 m) &&
       (p9ToBits3 (toP9 m)).contains ((m / 8) % 2 + ((m / 128) % 2) * 2 + ((m / 2048) % 2) * 4) &&
       isTightRep (applyWordQ3 (canonWordQ3 m) m))) = true := by decide

private lemma checkTightForList_append (md0 : ℕ) (l1 l2 : List ℕ) :
    checkTightForList md0 (l1 ++ l2) = (checkTightForList md0 l1 && checkTightForList md0 l2) := by
  simp only [checkTightForList, List.all_append]

private theorem q4_chk_0 : checkTightFor 986 = true := by decide
private theorem q4_chk_1 : checkTightFor 975 = true := by decide
private theorem q4_chk_2_a : checkTightForList 2014 [84, 126, 222, 374, 628, 636, 638, 764, 1238, 1366, 1374, 1526, 1532, 1654, 1660, 1662] = true := by decide
private theorem q4_chk_2_b : checkTightForList 2014 [1748, 1782, 1788, 2014, 2260, 2268, 2270, 2300, 2420, 2518, 2524, 2526, 2550, 2556, 2644, 2646] = true := by decide
private theorem q4_chk_2_c : checkTightForList 2014 [2676, 2678, 2772, 2774, 2804, 2806, 2900, 2902, 3028, 3030, 3454, 3668, 3670, 3700, 3702, 3924, 3926] = true := by decide
private theorem q4_chk_2 : checkTightFor 2014 = true := by
  have hsplit : byC0 (faceC0 2014) = [84, 126, 222, 374, 628, 636, 638, 764, 1238, 1366, 1374, 1526, 1532, 1654, 1660, 1662] ++ [1748, 1782, 1788, 2014, 2260, 2268, 2270, 2300, 2420, 2518, 2524, 2526, 2550, 2556, 2644, 2646] ++ [2676, 2678, 2772, 2774, 2804, 2806, 2900, 2902, 3028, 3030, 3454, 3668, 3670, 3700, 3702, 3924, 3926] := by decide
  unfold checkTightFor; rw [hsplit, checkTightForList_append, checkTightForList_append, q4_chk_2_a, q4_chk_2_b, q4_chk_2_c]
  rfl
private theorem q4_chk_3 : checkTightFor 869 = true := by decide
private theorem q4_chk_4 : checkTightFor 279 = true := by decide
private theorem q4_chk_5 : checkTightFor 1647 = true := by decide
private theorem q4_chk_6_a : checkTightForList 879 [69, 231, 237, 359, 621, 869, 879, 975, 997, 1095, 1223, 1231, 1255, 1613, 1639, 1647] = true := by decide
private theorem q4_chk_6_b : checkTightForList 879 [1735, 1743, 1767, 2029, 2125, 2253, 2255, 2285, 2375, 2413, 2415, 2509, 2511, 2541, 3047, 3141] = true := by decide
private theorem q4_chk_6_c : checkTightForList 879 [3143, 3149, 3151, 3173, 3175, 3181, 3183, 3397, 3405, 3429, 3437, 3653, 3655, 3685, 3687, 3909, 3941] = true := by decide
private theorem q4_chk_6 : checkTightFor 879 = true := by
  have hsplit : byC0 (faceC0 879) = [69, 231, 237, 359, 621, 869, 879, 975, 997, 1095, 1223, 1231, 1255, 1613, 1639, 1647] ++ [1735, 1743, 1767, 2029, 2125, 2253, 2255, 2285, 2375, 2413, 2415, 2509, 2511, 2541, 3047, 3141] ++ [3143, 3149, 3151, 3173, 3175, 3181, 3183, 3397, 3405, 3429, 3437, 3653, 3655, 3685, 3687, 3909, 3941] := by decide
  unfold checkTightFor; rw [hsplit, checkTightForList_append, checkTightForList_append, q4_chk_6_a, q4_chk_6_b, q4_chk_6_c]
  rfl
private theorem q4_chk_7 : checkTightFor 358 = true := by decide
private theorem q4_chk_8 : checkTightFor 1662 = true := by decide
private theorem q4_chk_9 : checkTightFor 0 = true := by decide
private theorem q4_chk_10 : checkTightFor 307 = true := by decide
private theorem q4_chk_11 : checkTightFor 319 = true := by decide
private theorem q4_chk_12 : checkTightFor 311 = true := by decide
private theorem q4_chk_13 : checkTightFor 123 = true := by decide
private theorem q4_chk_14 : checkTightFor 1641 = true := by decide
private theorem q4_chk_15 : checkTightFor 1639 = true := by decide
private theorem q4_chk_16 : checkTightFor 874 = true := by decide
private theorem q4_chk_17 : checkTightFor 379 = true := by decide
private theorem q4_chk_18 : checkTightFor 21 = true := by decide
private theorem q4_chk_19 : checkTightFor 875 = true := by decide
private theorem q4_chk_20 : checkTightFor 359 = true := by decide
private lemma checkTightFor_of_rep (m : ℕ) (hm : isTightRep m = true) : checkTightFor m = true := by
  simp [isTightRep] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q4_chk_0
  · exact q4_chk_1
  · exact q4_chk_2
  · exact q4_chk_3
  · exact q4_chk_4
  · exact q4_chk_5
  · exact q4_chk_6
  · exact q4_chk_7
  · exact q4_chk_8
  · exact q4_chk_9
  · exact q4_chk_10
  · exact q4_chk_11
  · exact q4_chk_12
  · exact q4_chk_13
  · exact q4_chk_14
  · exact q4_chk_15
  · exact q4_chk_16
  · exact q4_chk_17
  · exact q4_chk_18
  · exact q4_chk_19
  · exact q4_chk_20


/- #### Part Q4-B: `q3Mask`, `Aut(Q_3)` invariance, and Pointwise `Q_4` Upper Bound -/

private lemma bit_of_byte (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1)
    (h4 : b4 ≤ 1) (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1) :
    let m := b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128
    m < 256 ∧
    (m / 1) % 2 = b0 ∧ (m / 2) % 2 = b1 ∧ (m / 4) % 2 = b2 ∧ (m / 8) % 2 = b3 ∧
    (m / 16) % 2 = b4 ∧ (m / 32) % 2 = b5 ∧ (m / 64) % 2 = b6 ∧ (m / 128) % 2 = b7 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma bit_of_mask12 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : ℕ)
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1)
    (h4 : b4 ≤ 1) (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1)
    (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1) (h11 : b11 ≤ 1) :
    let m := b0 * 1 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 +
             b6 * 64 + b7 * 128 + b8 * 256 + b9 * 512 + b10 * 1024 + b11 * 2048
    m < 4096 ∧
    (m / 1) % 2 = b0 ∧ (m / 2) % 2 = b1 ∧ (m / 4) % 2 = b2 ∧ (m / 8) % 2 = b3 ∧
    (m / 16) % 2 = b4 ∧ (m / 32) % 2 = b5 ∧ (m / 64) % 2 = b6 ∧ (m / 128) % 2 = b7 ∧
    (m / 256) % 2 = b8 ∧ (m / 512) % 2 = b9 ∧ (m / 1024) % 2 = b10 ∧ (m / 2048) % 2 = b11 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma bit_of_u32 (q0 q1 q2 q3 : ℕ) (h0 : q0 < 256) (h1 : q1 < 256) (h2 : q2 < 256) (h3 : q3 < 256) :
    let g := q0 + q1 * 256 + q2 * 65536 + q3 * 16777216
    (∀ d, d < 8 → (g / 2 ^ d) % 2 = (q0 / 2 ^ d) % 2) ∧
    (∀ d, d < 8 → (g / 2 ^ (8 + d)) % 2 = (q1 / 2 ^ d) % 2) ∧
    (∀ d, d < 8 → (g / 2 ^ (16 + d)) % 2 = (q2 / 2 ^ d) % 2) ∧
    (∀ d, d < 8 → (g / 2 ^ (24 + d)) % 2 = (q3 / 2 ^ d) % 2) := by
  dsimp only
  have hmod : ∀ (a b d : ℕ), d < 8 → ((a + b * 256) / 2 ^ d) % 2 = (a / 2 ^ d) % 2 := by
    intro a b d hd
    have hpow : 2 ^ (d + 1) ∣ 256 := Nat.pow_dvd_pow 2 (by omega : d + 1 ≤ 8)
    obtain ⟨s, hs⟩ := hpow
    have heq : a + b * 256 = a + (b * 2 * s) * 2 ^ d := by
      calc a + b * 256 = a + b * (2 ^ (d + 1) * s) := by rw [hs]
        _ = a + b * (2 ^ d * 2 * s) := by rw [pow_succ]
        _ = a + (b * 2 * s) * 2 ^ d := by ring
    rw [heq, Nat.add_mul_div_right _ _ (by positivity)]
    rw [show a / 2 ^ d + b * 2 * s = a / 2 ^ d + 2 * (b * s) by ring, Nat.add_mul_mod_self_left]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [show q0 + q1 * 256 + q2 * 65536 + q3 * 16777216 = q0 + (q1 + q2 * 256 + q3 * 65536) * 256 by ring]
    exact hmod q0 (q1 + q2 * 256 + q3 * 65536) d hd
  · intro d hd
    have hdiv1 : (q0 + q1 * 256 + q2 * 65536 + q3 * 16777216) / 2 ^ (8 + d) =
        (q1 + (q2 + q3 * 256) * 256) / 2 ^ d := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 8 = 256 by decide]
      rw [show q0 + q1 * 256 + q2 * 65536 + q3 * 16777216 = q0 + (q1 + (q2 + q3 * 256) * 256) * 256 by ring]
      rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h0, zero_add]
    rw [hdiv1]
    exact hmod q1 (q2 + q3 * 256) d hd
  · intro d hd
    have hdiv2 : (q0 + q1 * 256 + q2 * 65536 + q3 * 16777216) / 2 ^ (16 + d) =
        (q2 + q3 * 256) / 2 ^ d := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 16 = 65536 by decide]
      rw [show q0 + q1 * 256 + q2 * 65536 + q3 * 16777216 = (q0 + q1 * 256) + (q2 + q3 * 256) * 65536 by ring]
      rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (show q0 + q1 * 256 < 65536 by omega), zero_add]
    rw [hdiv2]
    exact hmod q2 q3 d hd
  · intro d hd
    have hdiv3 : (q0 + q1 * 256 + q2 * 65536 + q3 * 16777216) / 2 ^ (24 + d) = q3 / 2 ^ d := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 24 = 16777216 by decide]
      rw [show q0 + q1 * 256 + q2 * 65536 + q3 * 16777216 = (q0 + q1 * 256 + q2 * 65536) + q3 * 16777216 by ring]
      rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (show q0 + q1 * 256 + q2 * 65536 < 16777216 by omega), zero_add]
    rw [hdiv3]

private noncomputable def q3Mask {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j k : Fin n) : ℕ :=
  let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
  let v000 := v
  let v100 := flip v i
  let v010 := flip v j
  let v001 := flip v k
  let v110 := flip v100 j
  let v101 := flip v100 k
  let v011 := flip v010 k
  let v111 := flip v110 k
  let e (u w : Fin n → Bool) (c : ℕ) := if H.Adj u w then c else 0
  e v000 v100 1 + e v001 v101 2 + e v010 v110 4 + e v011 v111 8 +
  e v000 v010 16 + e v001 v011 32 + e v100 v110 64 + e v101 v111 128 +
  e v000 v001 256 + e v010 v011 512 + e v100 v101 1024 + e v110 v111 2048

private lemma q3Mask_lt {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j k : Fin n) : q3Mask H v i j k < 4096 := by
  unfold q3Mask; dsimp only
  have hle : ∀ (u w : Fin n → Bool) (c : ℕ), (if H.Adj u w then c else 0) ≤ c := by
    intro u w c; split_ifs <;> omega
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (hle _ _ 1) (hle _ _ 2)) (hle _ _ 4)) (hle _ _ 8))
    (hle _ _ 16)) (hle _ _ 32)) (hle _ _ 64)) (hle _ _ 128)) (hle _ _ 256))
    (hle _ _ 512)) (hle _ _ 1024)) (hle _ _ 2048)) (by decide)

private lemma mask12_sum_lt (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) :
    (a0 % 2) * 1 + (a1 % 2) * 2 + (a2 % 2) * 4 + (a3 % 2) * 8 +
    (a4 % 2) * 16 + (a5 % 2) * 32 + (a6 % 2) * 64 + (a7 % 2) * 128 +
    (a8 % 2) * 256 + (a9 % 2) * 512 + (a10 % 2) * 1024 + (a11 % 2) * 2048 < 4096 := by
  have h0 := Nat.mod_lt a0 (by decide : 0 < 2); have h1 := Nat.mod_lt a1 (by decide : 0 < 2)
  have h2 := Nat.mod_lt a2 (by decide : 0 < 2); have h3 := Nat.mod_lt a3 (by decide : 0 < 2)
  have h4 := Nat.mod_lt a4 (by decide : 0 < 2); have h5 := Nat.mod_lt a5 (by decide : 0 < 2)
  have h6 := Nat.mod_lt a6 (by decide : 0 < 2); have h7 := Nat.mod_lt a7 (by decide : 0 < 2)
  have h8 := Nat.mod_lt a8 (by decide : 0 < 2); have h9 := Nat.mod_lt a9 (by decide : 0 < 2)
  have h10 := Nat.mod_lt a10 (by decide : 0 < 2); have h11 := Nat.mod_lt a11 (by decide : 0 < 2)
  omega

private lemma q3Mask_bits {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j k : Fin n) :
    let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
    let v000 := v
    let v100 := flip v i
    let v010 := flip v j
    let v001 := flip v k
    let v110 := flip v100 j
    let v101 := flip v100 k
    let v011 := flip v010 k
    let v111 := flip v110 k
    let m := q3Mask H v i j k
    (m / 1) % 2 = (if H.Adj v000 v100 then 1 else 0) ∧
    (m / 2) % 2 = (if H.Adj v001 v101 then 1 else 0) ∧
    (m / 4) % 2 = (if H.Adj v010 v110 then 1 else 0) ∧
    (m / 8) % 2 = (if H.Adj v011 v111 then 1 else 0) ∧
    (m / 16) % 2 = (if H.Adj v000 v010 then 1 else 0) ∧
    (m / 32) % 2 = (if H.Adj v001 v011 then 1 else 0) ∧
    (m / 64) % 2 = (if H.Adj v100 v110 then 1 else 0) ∧
    (m / 128) % 2 = (if H.Adj v101 v111 then 1 else 0) ∧
    (m / 256) % 2 = (if H.Adj v000 v001 then 1 else 0) ∧
    (m / 512) % 2 = (if H.Adj v010 v011 then 1 else 0) ∧
    (m / 1024) % 2 = (if H.Adj v100 v101 then 1 else 0) ∧
    (m / 2048) % 2 = (if H.Adj v110 v111 then 1 else 0) := by
  dsimp only
  have hmul : ∀ (p : Prop) [Decidable p] (c : ℕ), (if p then 1 else 0) * c = if p then c else 0 := by
    intro p _ c; split_ifs <;> omega
  have h := bit_of_mask12
    (if H.Adj v (Function.update v i (!v i)) then 1 else 0)
    (if H.Adj (Function.update v k (!v k)) (Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k)) then 1 else 0)
    (if H.Adj (Function.update v j (!v j)) (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) then 1 else 0)
    (if H.Adj (Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k)) (Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k)) then 1 else 0)
    (if H.Adj v (Function.update v j (!v j)) then 1 else 0)
    (if H.Adj (Function.update v k (!v k)) (Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k)) then 1 else 0)
    (if H.Adj (Function.update v i (!v i)) (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) then 1 else 0)
    (if H.Adj (Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k)) (Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k)) then 1 else 0)
    (if H.Adj v (Function.update v k (!v k)) then 1 else 0)
    (if H.Adj (Function.update v j (!v j)) (Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k)) then 1 else 0)
    (if H.Adj (Function.update v i (!v i)) (Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k)) then 1 else 0)
    (if H.Adj (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) (Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k)) then 1 else 0)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  simp only [hmul] at h
  exact h.2

private lemma q3Mask_c4Free {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (v : Fin n → Bool) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    isC4FreeQ3 (q3Mask H v i j k) = true := by
  unfold isC4FreeQ3
  have hb := q3Mask_bits H v i j k; dsimp only at hb
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
  have hsq : ∀ (u : Fin n → Bool) (r s : Fin n), r ≠ s →
      ¬(H.Adj u (Function.update u r (!u r)) ∧
        H.Adj (Function.update u s (!u s)) (Function.update (Function.update u r (!u r)) s (!Function.update u r (!u r) s)) ∧
        H.Adj u (Function.update u s (!u s)) ∧
        H.Adj (Function.update u r (!u r)) (Function.update (Function.update u r (!u r)) s (!Function.update u r (!u r) s))) := by
    intro u r s hrs ⟨h1, h2, h3, h4⟩
    exact no_square_of_c4_free H hfree u hrs ⟨h1, h4, h2.symm, h3.symm⟩
  have h4 : ∀ (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s],
      ¬(p ∧ q ∧ r ∧ s) →
      (!((if p then 1 else 0) == 1 && (if q then 1 else 0) == 1 &&
         (if r then 1 else 0) == 1 && (if s then 1 else 0) == 1)) = true := by
    intro p q r s _ _ _ _ h; split_ifs <;> simp_all
  have hc1 := hsq v i j hij
  have hc2 : ¬(H.Adj (Function.update v k (!v k)) (Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k)) ∧
      H.Adj (Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k)) (Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k)) ∧
      H.Adj (Function.update v k (!v k)) (Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k)) ∧
      H.Adj (Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k)) (Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k))) := by
    have h := hsq (Function.update v k (!v k)) i j hij
    have e1 : Function.update (Function.update v k (!v k)) i (!Function.update v k (!v k) i) =
        Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k) := flip_comm v hik.symm
    have e2 : Function.update (Function.update v k (!v k)) j (!Function.update v k (!v k) j) =
        Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k) := flip_comm v hjk.symm
    have e3 : Function.update (Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k)) j
          (!Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k) j) =
        Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k
          (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k) := flip_comm _ hjk.symm
    rw [e1, e2, e3] at h; exact h
  have hc3 := hsq v i k hik
  have hc4 : ¬(H.Adj (Function.update v j (!v j)) (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) ∧
      H.Adj (Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k)) (Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k)) ∧
      H.Adj (Function.update v j (!v j)) (Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k)) ∧
      H.Adj (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) (Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k))) := by
    have h := hsq (Function.update v j (!v j)) i k hik
    rw [flip_comm v hij.symm] at h; exact h
  have hc5 := hsq v j k hjk
  have hc6 := hsq (Function.update v i (!v i)) j k hjk
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨h4 _ _ _ _ hc1, h4 _ _ _ _ hc2⟩, h4 _ _ _ _ hc3⟩, h4 _ _ _ _ hc4⟩, h4 _ _ _ _ hc5⟩, h4 _ _ _ _ hc6⟩

private lemma q3Mask_flip_i {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    q3Mask H (Function.update v i (!v i)) i j k = d4FlipA (q3Mask H v i j k) := by
  unfold d4FlipA
  have hb := q3Mask_bits H v i j k; dsimp only at hb
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
  unfold q3Mask; dsimp only
  have hmul : ∀ (p : Prop) [Decidable p] (c : ℕ), (if p then 1 else 0) * c = if p then c else 0 := by
    intro p _ c; split_ifs <;> omega
  simp only [hmul, flip_invol]
  simp only [SimpleGraph.adj_comm H (Function.update v i (!v i)) v,
    SimpleGraph.adj_comm H (Function.update (Function.update v i (!v i)) k _) (Function.update v k _),
    SimpleGraph.adj_comm H (Function.update (Function.update v i (!v i)) j _) (Function.update v j _),
    SimpleGraph.adj_comm H (Function.update (Function.update (Function.update v i (!v i)) j _) k _) (Function.update (Function.update v j _) k _)]
  try ring

private lemma q3Mask_flip_j {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    q3Mask H (Function.update v j (!v j)) i j k = d4FlipB (q3Mask H v i j k) := by
  unfold d4FlipB
  have hb := q3Mask_bits H v i j k; dsimp only at hb
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
  unfold q3Mask; dsimp only
  have hmul : ∀ (p : Prop) [Decidable p] (c : ℕ), (if p then 1 else 0) * c = if p then c else 0 := by
    intro p _ c; split_ifs <;> omega
  have e1 : Function.update (Function.update v j (!v j)) i (!Function.update v j (!v j) i) =
      Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) := flip_comm v hij.symm
  simp only [hmul, e1, flip_invol]
  simp only [SimpleGraph.adj_comm H (Function.update v j (!v j)) v,
    SimpleGraph.adj_comm H (Function.update (Function.update v j (!v j)) k _) (Function.update v k _),
    SimpleGraph.adj_comm H (Function.update (Function.update v i (!v i)) j _) (Function.update v i _),
    SimpleGraph.adj_comm H (Function.update (Function.update (Function.update v i (!v i)) j _) k _) (Function.update (Function.update v i _) k _)]
  try ring

private lemma q3Mask_flip_k {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    q3Mask H (Function.update v k (!v k)) i j k = re21 (q3Mask H v i j k) := by
  unfold re21
  have hb := q3Mask_bits H v i j k; dsimp only at hb
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
  unfold q3Mask; dsimp only
  have hmul : ∀ (p : Prop) [Decidable p] (c : ℕ), (if p then 1 else 0) * c = if p then c else 0 := by
    intro p _ c; split_ifs <;> omega
  have e1 : Function.update (Function.update v k (!v k)) i (!Function.update v k (!v k) i) =
      Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k) := flip_comm v hik.symm
  have e2 : Function.update (Function.update v k (!v k)) j (!Function.update v k (!v k) j) =
      Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k) := flip_comm v hjk.symm
  have e3 : Function.update (Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k)) j
        (!Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k) j) =
      Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k
        (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k) := flip_comm _ hjk.symm
  simp only [hmul, e1, e2, e3, flip_invol]
  simp only [SimpleGraph.adj_comm H (Function.update v k (!v k)) v,
    SimpleGraph.adj_comm H (Function.update (Function.update v j (!v j)) k _) (Function.update v j _),
    SimpleGraph.adj_comm H (Function.update (Function.update v i (!v i)) k _) (Function.update v i _),
    SimpleGraph.adj_comm H (Function.update (Function.update (Function.update v i (!v i)) j _) k _) (Function.update (Function.update v i _) j _)]
  try ring

private lemma q3Mask_swap_ij {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k : Fin n} (hij : i ≠ j) :
    q3Mask H v j i k = d4SwapAB (q3Mask H v i j k) := by
  unfold d4SwapAB
  have hb := q3Mask_bits H v i j k; dsimp only at hb
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
  unfold q3Mask; dsimp only
  have hmul : ∀ (p : Prop) [Decidable p] (c : ℕ), (if p then 1 else 0) * c = if p then c else 0 := by
    intro p _ c; split_ifs <;> omega
  have e1 : Function.update (Function.update v j (!v j)) i (!Function.update v j (!v j) i) =
      Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) := flip_comm v hij.symm
  simp only [hmul, e1]
  try ring

private lemma q3Mask_swap_jk {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k : Fin n} (hjk : j ≠ k) :
    q3Mask H v i k j = re10 (q3Mask H v i j k) := by
  unfold re10
  have hb := q3Mask_bits H v i j k; dsimp only at hb
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
  unfold q3Mask; dsimp only
  have hmul : ∀ (p : Prop) [Decidable p] (c : ℕ), (if p then 1 else 0) * c = if p then c else 0 := by
    intro p _ c; split_ifs <;> omega
  have e1 : Function.update (Function.update v k (!v k)) j (!Function.update v k (!v k) j) =
      Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k) := flip_comm v hjk.symm
  have e2 : Function.update (Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k)) j
        (!Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k) j) =
      Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k
        (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k) := flip_comm _ hjk.symm
  simp only [hmul, e1, e2]
  try ring

private lemma q3Mask_re11 {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    q3Mask H (Function.update v j (!v j)) i k j = re11 (q3Mask H v i j k) := by
  have hcomp : ∀ m < 4096, re21 (re10 m) = re11 m :=
    fun m hm => of_decide_eq_true (allPow2_spec 12 0 (fun m => decide (re21 (re10 m) = re11 m)) (by decide) m (Nat.zero_le _) (by omega))
  rw [← hcomp (q3Mask H v i j k) (q3Mask_lt H v i j k), ← q3Mask_swap_jk H v hjk]
  exact q3Mask_flip_k H v hik hjk.symm hij

private lemma q3Mask_re00 {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    q3Mask H v j k i = re00 (q3Mask H v i j k) := by
  have hcomp : ∀ m < 4096, re10 (d4SwapAB m) = re00 m :=
    fun m hm => of_decide_eq_true (allPow2_spec 12 0 (fun m => decide (re10 (d4SwapAB m) = re00 m)) (by decide) m (Nat.zero_le _) (by omega))
  rw [← hcomp (q3Mask H v i j k) (q3Mask_lt H v i j k), ← q3Mask_swap_ij H v hij, ← q3Mask_swap_jk H v hik]

private lemma q3Mask_re01 {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    q3Mask H (Function.update v i (!v i)) j k i = re01 (q3Mask H v i j k) := by
  have hcomp : ∀ m < 4096, re21 (re00 m) = re01 m :=
    fun m hm => of_decide_eq_true (allPow2_spec 12 0 (fun m => decide (re21 (re00 m) = re01 m)) (by decide) m (Nat.zero_le _) (by omega))
  rw [← hcomp (q3Mask H v i j k) (q3Mask_lt H v i j k), ← q3Mask_re00 H v hij hik]
  exact q3Mask_flip_k H v hjk hik.symm hij.symm


private lemma wDot_comm (a b : WData) (hwt : a.wt = b.wt) : wDot a b = wDot b a := by
  unfold wDot; rw [hwt]; ring

private lemma wDot_zero_left (b : WData) : wDot wZero b = 0 := by
  unfold wDot wZero; ring

private lemma wDot_zero_right (a : WData) : wDot a wZero = 0 := by
  unfold wDot wZero; ring

private lemma wDot_le_diag (a b : WData) (hwt : a.wt = b.wt) (hwn : 0 ≤ a.wt)
    (ha : wDot a a ≤ 10016848) (hb : wDot b b ≤ 10016848) : wDot a b ≤ 10016848 := by
  unfold wDot at ha hb ⊢
  rw [← hwt] at hb
  have hsq : 0 ≤ (a.x0 - b.x0)^2 + (a.x1 - b.x1)^2 + (a.x2 - b.x2)^2 + (a.x3 - b.x3)^2 +
      (a.x4 - b.x4)^2 + (a.x5 - b.x5)^2 + (a.x6 - b.x6)^2 + (a.x7 - b.x7)^2 +
      (a.x8 - b.x8)^2 + (a.x9 - b.x9)^2 := by positivity
  have hmul : 0 ≤ a.wt * ((a.x0 - b.x0)^2 + (a.x1 - b.x1)^2 + (a.x2 - b.x2)^2 + (a.x3 - b.x3)^2 +
      (a.x4 - b.x4)^2 + (a.x5 - b.x5)^2 + (a.x6 - b.x6)^2 + (a.x7 - b.x7)^2 +
      (a.x8 - b.x8)^2 + (a.x9 - b.x9)^2) := mul_nonneg hwn hsq
  linarith

private lemma wDot_actWFlipA (f : ℕ) (a b : WData) :
    wDot (actWFlipA f a) (actWFlipA f b) = wDot a b := by
  match f with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
    simp only [actWFlipA, wDot]; try ring
  | n + 15 => rfl

private lemma wDot_actWFlipB (f : ℕ) (a b : WData) :
    wDot (actWFlipB f a) (actWFlipB f b) = wDot a b := by
  match f with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
    simp only [actWFlipB, wDot]; try ring
  | n + 15 => rfl

private lemma wDot_actWSwapAB (f : ℕ) (a b : WData) :
    wDot (actWSwapAB f a) (actWSwapAB f b) = wDot a b := by
  match f with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
    simp only [actWSwapAB, wDot]; try ring
  | n + 15 => rfl

private lemma getW_props (m : ℕ) (hm : m < 4096) :
    (isTight m = false → getW m = wZero) ∧
    (isTight m = true → (getW m).wt = wtQ2 (faceC0 m)) ∧
    0 ≤ (getW m).wt ∧
    wDot (getW m) (getW m) ≤ 10016848 := by
  have h := allPow2_spec 12 0 _ q4_cert_W_props m (Nat.zero_le _) (by omega)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨?_, ?_, h.1.2, h.2⟩
  · intro hf
    rcases h.1.1.1 with ht | hw
    · exact absurd (hf.symm.trans ht) (by decide)
    · exact hw
  · intro ht
    rcases h.1.1.2 with hf | hw
    · exact absurd (ht.symm.trans hf) (by decide)
    · exact hw

private lemma isTight_inv_all (m : ℕ) (hm : m < 4096) :
    isTight (d4FlipA m) = isTight m ∧ isTight (d4FlipB m) = isTight m ∧
    isTight (d4SwapAB m) = isTight m ∧ isTight (re21 m) = isTight m ∧
    isTight (re10 m) = isTight m ∧ isTight (re11 m) = isTight m ∧
    isTight (re00 m) = isTight m ∧ isTight (re01 m) = isTight m := by
  have h := all4096_of_quarters pTightInv
    q4_cert_tight_inv_0 q4_cert_tight_inv_1 q4_cert_tight_inv_2 q4_cert_tight_inv_3 m hm
  unfold pTightInv at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
         h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma getScoreQ3_eq_exact (m : ℕ) (hm : m < 4096) (ht : isTight m = true) :
    getScoreQ3 m = scoreQ3Exact m := by
  have h := allPow2_spec 12 0 _ q4_cert_scoreQ3_tight m (Nat.zero_le _) (by omega)
  simp only [ht, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h

private lemma scoreQ3Exact_bounds (m : ℕ) (hm : m < 4096) (hc4 : isC4FreeQ3 m = true) :
    scoreQ3Exact m ≤ 6563955920 ∧ (isTight m = false → scoreQ3Exact m ≤ 6230197388) := by
  have h := all4096_of_quarters pScoreQ3Bounds
    q4_cert_scoreQ3_bounds_0 q4_cert_scoreQ3_bounds_1 q4_cert_scoreQ3_bounds_2 q4_cert_scoreQ3_bounds_3 m hm
  unfold pScoreQ3Bounds at h
  simp only [hc4, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun hf => ?_⟩
  rcases h.2 with ht | hle
  · simp [hf] at ht
  · exact hle

private lemma getW_d4_inv (m : ℕ) (hm : m < 4096) (ht : isTight m = true) :
    getW (d4FlipA m) = actWFlipA (faceC0 m) (getW m) ∧
    getW (d4FlipB m) = actWFlipB (faceC0 m) (getW m) ∧
    getW (d4SwapAB m) = actWSwapAB (faceC0 m) (getW m) := by
  have h := allPow2_spec 12 0 _ q4_cert_W_d4_inv m (Nat.zero_le _) (by omega)
  simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma wDot_getW_comm (m1 m2 : ℕ) (h1 : m1 < 4096) (h2 : m2 < 4096)
    (hf : faceC0 m1 = faceC0 m2) : wDot (getW m1) (getW m2) = wDot (getW m2) (getW m1) := by
  by_cases ht1 : isTight m1 = true
  · by_cases ht2 : isTight m2 = true
    · exact wDot_comm _ _ (by rw [(getW_props m1 h1).2.1 ht1, (getW_props m2 h2).2.1 ht2, hf])
    · have hf2 : isTight m2 = false := Bool.eq_false_iff.mpr ht2
      rw [(getW_props m2 h2).1 hf2, wDot_zero_right, wDot_zero_left]
  · have hf1 : isTight m1 = false := Bool.eq_false_iff.mpr ht1
    rw [(getW_props m1 h1).1 hf1, wDot_zero_left, wDot_zero_right]

private lemma wDot_getW_le (m1 m2 : ℕ) (h1 : m1 < 4096) (h2 : m2 < 4096)
    (hf : faceC0 m1 = faceC0 m2) : wDot (getW m1) (getW m2) ≤ 10016848 := by
  by_cases ht1 : isTight m1 = true
  · by_cases ht2 : isTight m2 = true
    · exact wDot_le_diag _ _ (by rw [(getW_props m1 h1).2.1 ht1, (getW_props m2 h2).2.1 ht2, hf])
        (getW_props m1 h1).2.2.1 (getW_props m1 h1).2.2.2 (getW_props m2 h2).2.2.2
    · have hf2 : isTight m2 = false := Bool.eq_false_iff.mpr ht2
      rw [(getW_props m2 h2).1 hf2, wDot_zero_right]; decide
  · have hf1 : isTight m1 = false := Bool.eq_false_iff.mpr ht1
    rw [(getW_props m1 h1).1 hf1, wDot_zero_left]; decide

private lemma wDot_getW_d4FlipA (m1 m2 : ℕ) (h1 : m1 < 4096) (h2 : m2 < 4096)
    (hf : faceC0 m1 = faceC0 m2) :
    wDot (getW (d4FlipA m1)) (getW (d4FlipA m2)) = wDot (getW m1) (getW m2) := by
  by_cases ht1 : isTight m1 = true
  · by_cases ht2 : isTight m2 = true
    · rw [(getW_d4_inv m1 h1 ht1).1, (getW_d4_inv m2 h2 ht2).1, hf, wDot_actWFlipA]
    · have hf2 : isTight m2 = false := Bool.eq_false_iff.mpr ht2
      have hf2' : isTight (d4FlipA m2) = false := by rw [(isTight_inv_all m2 h2).1, hf2]
      have hd2 : d4FlipA m2 < 4096 := by unfold d4FlipA; omega
      rw [(getW_props _ hd2).1 hf2', (getW_props m2 h2).1 hf2, wDot_zero_right, wDot_zero_right]
  · have hf1 : isTight m1 = false := Bool.eq_false_iff.mpr ht1
    have hf1' : isTight (d4FlipA m1) = false := by rw [(isTight_inv_all m1 h1).1, hf1]
    have hd1 : d4FlipA m1 < 4096 := by unfold d4FlipA; omega
    rw [(getW_props _ hd1).1 hf1', (getW_props m1 h1).1 hf1, wDot_zero_left, wDot_zero_left]

private lemma wDot_getW_d4FlipB (m1 m2 : ℕ) (h1 : m1 < 4096) (h2 : m2 < 4096)
    (hf : faceC0 m1 = faceC0 m2) :
    wDot (getW (d4FlipB m1)) (getW (d4FlipB m2)) = wDot (getW m1) (getW m2) := by
  by_cases ht1 : isTight m1 = true
  · by_cases ht2 : isTight m2 = true
    · rw [(getW_d4_inv m1 h1 ht1).2.1, (getW_d4_inv m2 h2 ht2).2.1, hf, wDot_actWFlipB]
    · have hf2 : isTight m2 = false := Bool.eq_false_iff.mpr ht2
      have hf2' : isTight (d4FlipB m2) = false := by rw [(isTight_inv_all m2 h2).2.1, hf2]
      have hd2 : d4FlipB m2 < 4096 := by unfold d4FlipB; omega
      rw [(getW_props _ hd2).1 hf2', (getW_props m2 h2).1 hf2, wDot_zero_right, wDot_zero_right]
  · have hf1 : isTight m1 = false := Bool.eq_false_iff.mpr ht1
    have hf1' : isTight (d4FlipB m1) = false := by rw [(isTight_inv_all m1 h1).2.1, hf1]
    have hd1 : d4FlipB m1 < 4096 := by unfold d4FlipB; omega
    rw [(getW_props _ hd1).1 hf1', (getW_props m1 h1).1 hf1, wDot_zero_left, wDot_zero_left]

private lemma wDot_getW_d4SwapAB (m1 m2 : ℕ) (h1 : m1 < 4096) (h2 : m2 < 4096)
    (hf : faceC0 m1 = faceC0 m2) :
    wDot (getW (d4SwapAB m1)) (getW (d4SwapAB m2)) = wDot (getW m1) (getW m2) := by
  by_cases ht1 : isTight m1 = true
  · by_cases ht2 : isTight m2 = true
    · rw [(getW_d4_inv m1 h1 ht1).2.2, (getW_d4_inv m2 h2 ht2).2.2, hf, wDot_actWSwapAB]
    · have hf2 : isTight m2 = false := Bool.eq_false_iff.mpr ht2
      have hf2' : isTight (d4SwapAB m2) = false := by rw [(isTight_inv_all m2 h2).2.2.1, hf2]
      have hd2 : d4SwapAB m2 < 4096 := by unfold d4SwapAB; omega
      rw [(getW_props _ hd2).1 hf2', (getW_props m2 h2).1 hf2, wDot_zero_right, wDot_zero_right]
  · have hf1 : isTight m1 = false := Bool.eq_false_iff.mpr ht1
    have hf1' : isTight (d4SwapAB m1) = false := by rw [(isTight_inv_all m1 h1).2.2.1, hf1]
    have hd1 : d4SwapAB m1 < 4096 := by unfold d4SwapAB; omega
    rw [(getW_props _ hd1).1 hf1', (getW_props m1 h1).1 hf1, wDot_zero_left, wDot_zero_left]

private lemma faceC0_q3Mask_eq {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j k l : Fin n) :
    faceC0 (q3Mask H v i j k) = faceC0 (q3Mask H v i j l) := by
  unfold faceC0
  have h1 := q3Mask_bits H v i j k; dsimp only at h1
  have h2 := q3Mask_bits H v i j l; dsimp only at h2
  rw [h1.1, h1.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.1,
      h2.1, h2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.2.1]

private noncomputable def q2SosQ4 {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j k l : Fin n) : ℤ :=
  let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
  let t (u : Fin n → Bool) (p q r s : Fin n) : ℤ :=
    wDot (getW (q3Mask H u p q r)) (getW (q3Mask H u p q s))
  t v i j k l + t (flip v l) i j k l + t (flip v k) i j k l + t (flip (flip v k) l) i j k l +
  t v i k j l + t (flip v l) i k j l + t (flip v j) i k j l + t (flip (flip v j) l) i k j l +
  t v i l j k + t (flip v k) i l j k + t (flip v j) i l j k + t (flip (flip v j) k) i l j k +
  t v j k i l + t (flip v l) j k i l + t (flip v i) j k i l + t (flip (flip v i) l) j k i l +
  t v j l i k + t (flip v k) j l i k + t (flip v i) j l i k + t (flip (flip v i) k) j l i k +
  t v k l i j + t (flip v j) k l i j + t (flip v i) k l i j + t (flip (flip v i) j) k l i j

private lemma q2SosQ4_eq_faces {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
    q2SosQ4 H v i j k l =
      q2SosFaces (q3Mask H v j k l) (q3Mask H (flip v i) j k l)
                 (q3Mask H v i k l) (q3Mask H (flip v j) i k l)
                 (q3Mask H v i j l) (q3Mask H (flip v k) i j l)
                 (q3Mask H v i j k) (q3Mask H (flip v l) i j k) := by
  dsimp only
  unfold q2SosQ4 q2SosFaces
  dsimp only
  simp only [
    ← q3Mask_flip_k H _ hij hjk hik, ← q3Mask_flip_k H _ hij hjl hil,
    ← q3Mask_flip_k H _ hik hkl hil, ← q3Mask_flip_k H _ hjk hkl hjl,
    ← q3Mask_swap_jk H _ hjk, ← q3Mask_swap_jk H _ hjl, ← q3Mask_swap_jk H _ hkl,
    ← q3Mask_re11 H _ hij hjk hik, ← q3Mask_re11 H _ hij hjl hil,
    ← q3Mask_re11 H _ hik hkl hil, ← q3Mask_re11 H _ hjk hkl hjl,
    ← q3Mask_re00 H _ hij hik, ← q3Mask_re00 H _ hij hil,
    ← q3Mask_re00 H _ hik hil, ← q3Mask_re00 H _ hjk hjl,
    ← q3Mask_re01 H _ hij hjk hik, ← q3Mask_re01 H _ hij hjl hil,
    ← q3Mask_re01 H _ hik hkl hil, ← q3Mask_re01 H _ hjk hkl hjl,
    flip_comm v hkl.symm, flip_comm v hjl.symm, flip_comm v hjk.symm,
    flip_comm v hil.symm, flip_comm v hik.symm, flip_comm v hij.symm]

private noncomputable def scoreQ4 {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j k l : Fin n) : ℤ :=
  let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
  scoreQ3Exact (q3Mask H v j k l) + scoreQ3Exact (q3Mask H (flip v i) j k l) +
  scoreQ3Exact (q3Mask H v i k l) + scoreQ3Exact (q3Mask H (flip v j) i k l) +
  scoreQ3Exact (q3Mask H v i j l) + scoreQ3Exact (q3Mask H (flip v k) i j l) +
  scoreQ3Exact (q3Mask H v i j k) + scoreQ3Exact (q3Mask H (flip v l) i j k) +
  q2SosQ4 H v i j k l

private lemma q4_bits_match (e : Fin 32 → ℕ) (he : ∀ k, e k ≤ 1) :
    let ma0 := e 2 * 1 + e 5 * 2 + e 8 * 4 + e 10 * 8 + e 1 * 16 + e 4 * 32 + e 13 * 64 + e 15 * 128 + e 0 * 256 + e 7 * 512 + e 12 * 1024 + e 17 * 2048
    let ma1 := e 22 * 1 + e 24 * 2 + e 26 * 4 + e 27 * 8 + e 21 * 16 + e 23 * 32 + e 29 * 64 + e 30 * 128 + e 20 * 256 + e 25 * 512 + e 28 * 1024 + e 31 * 2048
    let mb0 := e 3 * 1 + e 6 * 2 + e 9 * 4 + e 11 * 8 + e 1 * 16 + e 4 * 32 + e 21 * 64 + e 23 * 128 + e 0 * 256 + e 7 * 512 + e 20 * 1024 + e 25 * 2048
    let mb1 := e 14 * 1 + e 16 * 2 + e 18 * 4 + e 19 * 8 + e 13 * 16 + e 15 * 32 + e 29 * 64 + e 30 * 128 + e 12 * 256 + e 17 * 512 + e 28 * 1024 + e 31 * 2048
    let mc0 := e 3 * 1 + e 6 * 2 + e 14 * 4 + e 16 * 8 + e 2 * 16 + e 5 * 32 + e 22 * 64 + e 24 * 128 + e 0 * 256 + e 12 * 512 + e 20 * 1024 + e 28 * 2048
    let mc1 := e 9 * 1 + e 11 * 2 + e 18 * 4 + e 19 * 8 + e 8 * 16 + e 10 * 32 + e 26 * 64 + e 27 * 128 + e 7 * 256 + e 17 * 512 + e 25 * 1024 + e 31 * 2048
    let md0 := e 3 * 1 + e 9 * 2 + e 14 * 4 + e 18 * 8 + e 2 * 16 + e 8 * 32 + e 22 * 64 + e 26 * 128 + e 1 * 256 + e 13 * 512 + e 21 * 1024 + e 29 * 2048
    let md1 := e 6 * 1 + e 11 * 2 + e 16 * 4 + e 19 * 8 + e 5 * 16 + e 10 * 32 + e 24 * 64 + e 27 * 128 + e 4 * 256 + e 15 * 512 + e 23 * 1024 + e 30 * 2048
    let b4 := embD0 md0 + embC0New mc0 + embB0New mb0 + embA0New ma0
    faceC0 mc0 = faceC0 md0 ∧
    faceB0 mb0 = faceB0 mc0 ∧ faceC0 mb0 = faceB0 md0 ∧
    faceA0 ma0 = faceA0 mb0 ∧ faceB0 ma0 = faceA0 mc0 ∧ faceC0 ma0 = faceA0 md0 ∧
    extD1P9 b4 = toP9 md1 ∧ extC1P9 b4 = toP9 mc1 ∧ extB1P9 b4 = toP9 mb1 ∧ extA1P9 b4 = toP9 ma1 ∧
    extD1Base b4 + e 19 * 8 + e 27 * 128 + e 30 * 2048 = md1 ∧
    extC1Base b4 + e 19 * 8 + e 27 * 128 + e 31 * 2048 = mc1 ∧
    extB1Base b4 + e 19 * 8 + e 30 * 128 + e 31 * 2048 = mb1 ∧
    extA1Base b4 + e 27 * 8 + e 30 * 128 + e 31 * 2048 = ma1 ∧
    (md1 / 8) % 2 + ((md1 / 128) % 2) * 2 + ((md1 / 2048) % 2) * 4 = e 19 + e 27 * 2 + e 30 * 4 := by
  dsimp only
  have hma0 := bit_of_mask12 (e 2) (e 5) (e 8) (e 10) (e 1) (e 4) (e 13) (e 15) (e 0) (e 7) (e 12) (e 17) (he 2) (he 5) (he 8) (he 10) (he 1) (he 4) (he 13) (he 15) (he 0) (he 7) (he 12) (he 17)
  have hma1 := bit_of_mask12 (e 22) (e 24) (e 26) (e 27) (e 21) (e 23) (e 29) (e 30) (e 20) (e 25) (e 28) (e 31) (he 22) (he 24) (he 26) (he 27) (he 21) (he 23) (he 29) (he 30) (he 20) (he 25) (he 28) (he 31)
  have hmb0 := bit_of_mask12 (e 3) (e 6) (e 9) (e 11) (e 1) (e 4) (e 21) (e 23) (e 0) (e 7) (e 20) (e 25) (he 3) (he 6) (he 9) (he 11) (he 1) (he 4) (he 21) (he 23) (he 0) (he 7) (he 20) (he 25)
  have hmb1 := bit_of_mask12 (e 14) (e 16) (e 18) (e 19) (e 13) (e 15) (e 29) (e 30) (e 12) (e 17) (e 28) (e 31) (he 14) (he 16) (he 18) (he 19) (he 13) (he 15) (he 29) (he 30) (he 12) (he 17) (he 28) (he 31)
  have hmc0 := bit_of_mask12 (e 3) (e 6) (e 14) (e 16) (e 2) (e 5) (e 22) (e 24) (e 0) (e 12) (e 20) (e 28) (he 3) (he 6) (he 14) (he 16) (he 2) (he 5) (he 22) (he 24) (he 0) (he 12) (he 20) (he 28)
  have hmc1 := bit_of_mask12 (e 9) (e 11) (e 18) (e 19) (e 8) (e 10) (e 26) (e 27) (e 7) (e 17) (e 25) (e 31) (he 9) (he 11) (he 18) (he 19) (he 8) (he 10) (he 26) (he 27) (he 7) (he 17) (he 25) (he 31)
  have hmd0 := bit_of_mask12 (e 3) (e 9) (e 14) (e 18) (e 2) (e 8) (e 22) (e 26) (e 1) (e 13) (e 21) (e 29) (he 3) (he 9) (he 14) (he 18) (he 2) (he 8) (he 22) (he 26) (he 1) (he 13) (he 21) (he 29)
  have hmd1 := bit_of_mask12 (e 6) (e 11) (e 16) (e 19) (e 5) (e 10) (e 24) (e 27) (e 4) (e 15) (e 23) (e 30) (he 6) (he 11) (he 16) (he 19) (he 5) (he 10) (he 24) (he 27) (he 4) (he 15) (he 23) (he 30)
  have hq0 := bit_of_byte (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (he 0) (he 1) (he 2) (he 3) (he 4) (he 5) (he 6) (he 7)
  have hq1 := bit_of_byte (e 8) (e 9) (e 10) (e 11) (e 12) (e 13) (e 14) (e 15) (he 8) (he 9) (he 10) (he 11) (he 12) (he 13) (he 14) (he 15)
  have hq2 := bit_of_byte (e 16) (e 17) (e 18) 0 (e 20) (e 21) (e 22) (e 23) (he 16) (he 17) (he 18) (by omega) (he 20) (he 21) (he 22) (he 23)
  have hq3 := bit_of_byte (e 24) (e 25) (e 26) 0 (e 28) (e 29) 0 0 (he 24) (he 25) (he 26) (by omega) (he 28) (he 29) (by omega) (by omega)
  have hu32 := bit_of_u32 _ _ _ _ hq0.1 hq1.1 hq2.1 hq3.1
  set g4 := (e 0 + e 1 * 2 + e 2 * 4 + e 3 * 8 + e 4 * 16 + e 5 * 32 + e 6 * 64 + e 7 * 128) +
            (e 8 + e 9 * 2 + e 10 * 4 + e 11 * 8 + e 12 * 16 + e 13 * 32 + e 14 * 64 + e 15 * 128) * 256 +
            (e 16 + e 17 * 2 + e 18 * 4 + 0 * 8 + e 20 * 16 + e 21 * 32 + e 22 * 64 + e 23 * 128) * 65536 +
            (e 24 + e 25 * 2 + e 26 * 4 + 0 * 8 + e 28 * 16 + e 29 * 32 + 0 * 64 + 0 * 128) * 16777216
  have hk4 : (g4 / 16) % 2 = e 4 := (hu32.1 4 (by omega)).trans hq0.2.2.2.2.2.1
  have hk5 : (g4 / 32) % 2 = e 5 := (hu32.1 5 (by omega)).trans hq0.2.2.2.2.2.2.1
  have hk6 : (g4 / 64) % 2 = e 6 := (hu32.1 6 (by omega)).trans hq0.2.2.2.2.2.2.2.1
  have hk7 : (g4 / 128) % 2 = e 7 := (hu32.1 7 (by omega)).trans hq0.2.2.2.2.2.2.2.2
  have hk8 : (g4 / 256) % 2 = e 8 := (hu32.2.1 0 (by omega)).trans hq1.2.1
  have hk9 : (g4 / 512) % 2 = e 9 := (hu32.2.1 1 (by omega)).trans hq1.2.2.1
  have hk10 : (g4 / 1024) % 2 = e 10 := (hu32.2.1 2 (by omega)).trans hq1.2.2.2.1
  have hk11 : (g4 / 2048) % 2 = e 11 := (hu32.2.1 3 (by omega)).trans hq1.2.2.2.2.1
  have hk12 : (g4 / 4096) % 2 = e 12 := (hu32.2.1 4 (by omega)).trans hq1.2.2.2.2.2.1
  have hk13 : (g4 / 8192) % 2 = e 13 := (hu32.2.1 5 (by omega)).trans hq1.2.2.2.2.2.2.1
  have hk14 : (g4 / 16384) % 2 = e 14 := (hu32.2.1 6 (by omega)).trans hq1.2.2.2.2.2.2.2.1
  have hk15 : (g4 / 32768) % 2 = e 15 := (hu32.2.1 7 (by omega)).trans hq1.2.2.2.2.2.2.2.2
  have hk16 : (g4 / 65536) % 2 = e 16 := (hu32.2.2.1 0 (by omega)).trans hq2.2.1
  have hk17 : (g4 / 131072) % 2 = e 17 := (hu32.2.2.1 1 (by omega)).trans hq2.2.2.1
  have hk18 : (g4 / 262144) % 2 = e 18 := (hu32.2.2.1 2 (by omega)).trans hq2.2.2.2.1
  have hk20 : (g4 / 1048576) % 2 = e 20 := (hu32.2.2.1 4 (by omega)).trans hq2.2.2.2.2.2.1
  have hk21 : (g4 / 2097152) % 2 = e 21 := (hu32.2.2.1 5 (by omega)).trans hq2.2.2.2.2.2.2.1
  have hk22 : (g4 / 4194304) % 2 = e 22 := (hu32.2.2.1 6 (by omega)).trans hq2.2.2.2.2.2.2.2.1
  have hk23 : (g4 / 8388608) % 2 = e 23 := (hu32.2.2.1 7 (by omega)).trans hq2.2.2.2.2.2.2.2.2
  have hk24 : (g4 / 16777216) % 2 = e 24 := (hu32.2.2.2 0 (by omega)).trans hq3.2.1
  have hk25 : (g4 / 33554432) % 2 = e 25 := (hu32.2.2.2 1 (by omega)).trans hq3.2.2.1
  have hk26 : (g4 / 67108864) % 2 = e 26 := (hu32.2.2.2 2 (by omega)).trans hq3.2.2.2.1
  have hk28 : (g4 / 268435456) % 2 = e 28 := (hu32.2.2.2 4 (by omega)).trans hq3.2.2.2.2.2.1
  have hk29 : (g4 / 536870912) % 2 = e 29 := (hu32.2.2.2 5 (by omega)).trans hq3.2.2.2.2.2.2.1
  have hb4_eq : embD0 (e 3 * 1 + e 9 * 2 + e 14 * 4 + e 18 * 8 + e 2 * 16 + e 8 * 32 + e 22 * 64 + e 26 * 128 + e 1 * 256 + e 13 * 512 + e 21 * 1024 + e 29 * 2048) + embC0New (e 3 * 1 + e 6 * 2 + e 14 * 4 + e 16 * 8 + e 2 * 16 + e 5 * 32 + e 22 * 64 + e 24 * 128 + e 0 * 256 + e 12 * 512 + e 20 * 1024 + e 28 * 2048) +
      embB0New (e 3 * 1 + e 6 * 2 + e 9 * 4 + e 11 * 8 + e 1 * 16 + e 4 * 32 + e 21 * 64 + e 23 * 128 + e 0 * 256 + e 7 * 512 + e 20 * 1024 + e 25 * 2048) + embA0New (e 2 * 1 + e 5 * 2 + e 8 * 4 + e 10 * 8 + e 1 * 16 + e 4 * 32 + e 13 * 64 + e 15 * 128 + e 0 * 256 + e 7 * 512 + e 12 * 1024 + e 17 * 2048) = g4 := by
    unfold embD0 embC0New embB0New embA0New
    simp only [hmd0, hmc0, hmb0, hma0, g4]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold faceC0; simp only [hmc0, hmd0]
  · unfold faceB0; simp only [hmb0, hmc0]
  · unfold faceC0 faceB0; simp only [hmb0, hmd0]
  · unfold faceA0; simp only [hma0, hmb0]
  · unfold faceB0 faceA0; simp only [hma0, hmc0]
  · unfold faceC0 faceA0; simp only [hma0, hmd0]
  · rw [hb4_eq]; unfold extD1P9 toP9; simp only [hmd1, hk4, hk5, hk6, hk10, hk11, hk15, hk16, hk23, hk24]
  · rw [hb4_eq]; unfold extC1P9 toP9; simp only [hmc1, hk7, hk8, hk9, hk10, hk11, hk17, hk18, hk25, hk26]
  · rw [hb4_eq]; unfold extB1P9 toP9; simp only [hmb1, hk12, hk13, hk14, hk15, hk16, hk17, hk18, hk28, hk29]
  · rw [hb4_eq]; unfold extA1P9 toP9; simp only [hma1, hk20, hk21, hk22, hk23, hk24, hk25, hk26, hk28, hk29]
  · rw [hb4_eq]; unfold extD1Base; simp only [hk4, hk5, hk6, hk10, hk11, hk15, hk16, hk23, hk24]; ring
  · rw [hb4_eq]; unfold extC1Base; simp only [hk7, hk8, hk9, hk10, hk11, hk17, hk18, hk25, hk26]; ring
  · rw [hb4_eq]; unfold extB1Base; simp only [hk12, hk13, hk14, hk15, hk16, hk17, hk18, hk28, hk29]; ring
  · rw [hb4_eq]; unfold extA1Base; simp only [hk20, hk21, hk22, hk23, hk24, hk25, hk26, hk28, hk29]; ring
  · simp only [hmd1]

private lemma getScoreQ3_inv (m : ℕ) (hm : m < 4096) (ht : isTight m = true) :
    getScoreQ3 (d4FlipA m) = getScoreQ3 m ∧
    getScoreQ3 (d4FlipB m) = getScoreQ3 m ∧
    getScoreQ3 (d4SwapAB m) = getScoreQ3 m ∧
    getScoreQ3 (re21 m) = getScoreQ3 m ∧
    getScoreQ3 (re10 m) = getScoreQ3 m := by
  have h := allPow2_spec 12 0 _ q4_cert_score_inv m (Nat.zero_le _) (by omega)
  simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma scoreQ3Exact_inv_tight (m : ℕ) (hm : m < 4096) (ht : isTight m = true) :
    scoreQ3Exact (d4FlipA m) = scoreQ3Exact m ∧
    scoreQ3Exact (d4FlipB m) = scoreQ3Exact m ∧
    scoreQ3Exact (d4SwapAB m) = scoreQ3Exact m ∧
    scoreQ3Exact (re21 m) = scoreQ3Exact m ∧
    scoreQ3Exact (re10 m) = scoreQ3Exact m := by
  have hi := isTight_inv_all m hm
  have hs := getScoreQ3_inv m hm ht
  have hdA : d4FlipA m < 4096 := mask12_sum_lt ..
  have hdB : d4FlipB m < 4096 := mask12_sum_lt ..
  have hdS : d4SwapAB m < 4096 := mask12_sum_lt ..
  have hd21 : re21 m < 4096 := mask12_sum_lt ..
  have hd10 : re10 m < 4096 := mask12_sum_lt ..
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← getScoreQ3_eq_exact _ hdA (by rw [hi.1, ht]), hs.1, getScoreQ3_eq_exact m hm ht]
  · rw [← getScoreQ3_eq_exact _ hdB (by rw [hi.2.1, ht]), hs.2.1, getScoreQ3_eq_exact m hm ht]
  · rw [← getScoreQ3_eq_exact _ hdS (by rw [hi.2.2.1, ht]), hs.2.2.1, getScoreQ3_eq_exact m hm ht]
  · rw [← getScoreQ3_eq_exact _ hd21 (by rw [hi.2.2.2.1, ht]), hs.2.2.2.1, getScoreQ3_eq_exact m hm ht]
  · rw [← getScoreQ3_eq_exact _ hd10 (by rw [hi.2.2.2.2.1, ht]), hs.2.2.2.2, getScoreQ3_eq_exact m hm ht]

private lemma mem_lists_of_tight (m : ℕ) (hm : m < 4096) (ht : isTight m = true) :
    m ∈ byC0 (faceC0 m) ∧
    m ∈ byB0C0 (faceB0 m * 16 + faceC0 m) ∧
    m ∈ byA0B0C0 (faceA0 m * 256 + faceB0 m * 16 + faceC0 m) ∧
    isValidP9 (toP9 m) = true ∧
    ((m / 8) % 2 + ((m / 128) % 2) * 2 + ((m / 2048) % 2) * 4) ∈ p9ToBits3 (toP9 m) ∧
    isTightRep (applyWordQ3 (canonWordQ3 m) m) = true := by
  have h := allPow2_spec 12 0 _ q4_cert_mem_lists m (Nat.zero_le _) (by omega)
  simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma scoreQ4_le_nontight {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hnt : let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
      ¬(isTight (q3Mask H v j k l) = true ∧ isTight (q3Mask H (flip v i) j k l) = true ∧
        isTight (q3Mask H v i k l) = true ∧ isTight (q3Mask H (flip v j) i k l) = true ∧
        isTight (q3Mask H v i j l) = true ∧ isTight (q3Mask H (flip v k) i j l) = true ∧
        isTight (q3Mask H v i j k) = true ∧ isTight (q3Mask H (flip v l) i j k) = true)) :
    scoreQ4 H v i j k l ≤ 52358192092 := by
  dsimp only at hnt
  unfold scoreQ4
  rw [q2SosQ4_eq_faces H v hij hik hil hjk hjl hkl]
  dsimp only
  let flip : (Fin n → Bool) → Fin n → (Fin n → Bool) := fun u r => Function.update u r (!u r)
  set ma0 := q3Mask H v j k l;          set ma1 := q3Mask H (flip v i) j k l
  set mb0 := q3Mask H v i k l;          set mb1 := q3Mask H (flip v j) i k l
  set mc0 := q3Mask H v i j l;          set mc1 := q3Mask H (flip v k) i j l
  set md0 := q3Mask H v i j k;          set md1 := q3Mask H (flip v l) i j k
  have ha0 := scoreQ3Exact_bounds ma0 (q3Mask_lt ..) (q3Mask_c4Free H hfree _ hjk hkl hjl)
  have ha1 := scoreQ3Exact_bounds ma1 (q3Mask_lt ..) (q3Mask_c4Free H hfree _ hjk hkl hjl)
  have hb0 := scoreQ3Exact_bounds mb0 (q3Mask_lt ..) (q3Mask_c4Free H hfree _ hik hkl hil)
  have hb1 := scoreQ3Exact_bounds mb1 (q3Mask_lt ..) (q3Mask_c4Free H hfree _ hik hkl hil)
  have hc0 := scoreQ3Exact_bounds mc0 (q3Mask_lt ..) (q3Mask_c4Free H hfree _ hij hjl hil)
  have hc1 := scoreQ3Exact_bounds mc1 (q3Mask_lt ..) (q3Mask_c4Free H hfree _ hij hjl hil)
  have hd0 := scoreQ3Exact_bounds md0 (q3Mask_lt ..) (q3Mask_c4Free H hfree _ hij hjk hik)
  have hd1 := scoreQ3Exact_bounds md1 (q3Mask_lt ..) (q3Mask_c4Free H hfree _ hij hjk hik)
  have hle24 : ∀ (u : Fin n → Bool) (p q r s : Fin n),
      wDot (getW (q3Mask H u p q r)) (getW (q3Mask H u p q s)) ≤ 10016848 :=
    fun u p q r s => wDot_getW_le _ _ (q3Mask_lt ..) (q3Mask_lt ..) (faceC0_q3Mask_eq H u p q r s)
  have h0L : ∀ m1 m2 : ℕ, m1 < 4096 → isTight m1 = false → wDot (getW m1) (getW m2) = 0 := by
    intro m1 m2 h1 hf; rw [(getW_props m1 h1).1 hf, wDot_zero_left]
  have h0R : ∀ m1 m2 : ℕ, m2 < 4096 → isTight m2 = false → wDot (getW m1) (getW m2) = 0 := by
    intro m1 m2 h2 hf; rw [(getW_props m2 h2).1 hf, wDot_zero_right]
  have hre_lt : ∀ m, re21 m < 4096 ∧ re10 m < 4096 ∧ re11 m < 4096 ∧ re00 m < 4096 ∧ re01 m < 4096 :=
    fun _ => ⟨mask12_sum_lt .., mask12_sum_lt .., mask12_sum_lt .., mask12_sum_lt .., mask12_sum_lt ..⟩
  -- Every one of the 24 terms in q2SosFaces is ≤ 10016848:
  have hle_w : ∀ (a b : ℕ), a < 4096 → b < 4096 → faceC0 a = faceC0 b → wDot (getW a) (getW b) ≤ 10016848 :=
    wDot_getW_le
  have hf_eq : ∀ (u : Fin n → Bool) (p q r s : Fin n),
      wDot (getW (q3Mask H u p q r)) (getW (q3Mask H u p q s)) ≤ 10016848 := hle24
  have hq2_all :
      wDot (getW md0) (getW mc0) ≤ 10016848 ∧ wDot (getW md1) (getW (re21 mc0)) ≤ 10016848 ∧
      wDot (getW (re21 md0)) (getW mc1) ≤ 10016848 ∧ wDot (getW (re21 md1)) (getW (re21 mc1)) ≤ 10016848 ∧
      wDot (getW (re10 md0)) (getW mb0) ≤ 10016848 ∧ wDot (getW (re10 md1)) (getW (re21 mb0)) ≤ 10016848 ∧
      wDot (getW (re11 md0)) (getW mb1) ≤ 10016848 ∧ wDot (getW (re11 md1)) (getW (re21 mb1)) ≤ 10016848 ∧
      wDot (getW (re10 mc0)) (getW (re10 mb0)) ≤ 10016848 ∧ wDot (getW (re10 mc1)) (getW (re11 mb0)) ≤ 10016848 ∧
      wDot (getW (re11 mc0)) (getW (re10 mb1)) ≤ 10016848 ∧ wDot (getW (re11 mc1)) (getW (re11 mb1)) ≤ 10016848 ∧
      wDot (getW (re00 md0)) (getW ma0) ≤ 10016848 ∧ wDot (getW (re00 md1)) (getW (re21 ma0)) ≤ 10016848 ∧
      wDot (getW (re01 md0)) (getW ma1) ≤ 10016848 ∧ wDot (getW (re01 md1)) (getW (re21 ma1)) ≤ 10016848 ∧
      wDot (getW (re00 mc0)) (getW (re10 ma0)) ≤ 10016848 ∧ wDot (getW (re00 mc1)) (getW (re11 ma0)) ≤ 10016848 ∧
      wDot (getW (re01 mc0)) (getW (re10 ma1)) ≤ 10016848 ∧ wDot (getW (re01 mc1)) (getW (re11 ma1)) ≤ 10016848 ∧
      wDot (getW (re00 mb0)) (getW (re00 ma0)) ≤ 10016848 ∧ wDot (getW (re00 mb1)) (getW (re01 ma0)) ≤ 10016848 ∧
      wDot (getW (re01 mb0)) (getW (re00 ma1)) ≤ 10016848 ∧ wDot (getW (re01 mb1)) (getW (re01 ma1)) ≤ 10016848 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact hle24 v i j k l
    · rw [← q3Mask_flip_k H v hij hjl hil]; exact hle24 (flip v l) i j k l
    · rw [← q3Mask_flip_k H v hij hjk hik]; exact hle24 (flip v k) i j k l
    · rw [← q3Mask_flip_k H (flip v l) hij hjk hik, ← q3Mask_flip_k H (flip v k) hij hjl hil, flip_comm v hkl.symm]
      exact hle24 (flip (flip v k) l) i j k l
    · rw [← q3Mask_swap_jk H v hjk]; exact hle24 v i k j l
    · rw [← q3Mask_swap_jk H (flip v l) hjk, ← q3Mask_flip_k H v hik hkl hil]; exact hle24 (flip v l) i k j l
    · rw [← q3Mask_re11 H v hij hjk hik]; exact hle24 (flip v j) i k j l
    · rw [← q3Mask_re11 H (flip v l) hij hjk hik, ← q3Mask_flip_k H (flip v j) hik hkl hil, flip_comm v hjl.symm]
      exact hle24 (flip (flip v j) l) i k j l
    · rw [← q3Mask_swap_jk H v hjl, ← q3Mask_swap_jk H v hkl]; exact hle24 v i l j k
    · rw [← q3Mask_swap_jk H (flip v k) hjl, ← q3Mask_re11 H v hik hkl hil]; exact hle24 (flip v k) i l j k
    · rw [← q3Mask_re11 H v hij hjl hil, ← q3Mask_swap_jk H (flip v j) hkl]; exact hle24 (flip v j) i l j k
    · rw [← q3Mask_re11 H (flip v k) hij hjl hil, ← q3Mask_re11 H (flip v j) hik hkl hil, flip_comm v hjk.symm]
      exact hle24 (flip (flip v j) k) i l j k
    · rw [← q3Mask_re00 H v hij hik]; exact hle24 v j k i l
    · rw [← q3Mask_re00 H (flip v l) hij hik, ← q3Mask_flip_k H v hjk hkl hjl]; exact hle24 (flip v l) j k i l
    · rw [← q3Mask_re01 H v hij hjk hik]; exact hle24 (flip v i) j k i l
    · rw [← q3Mask_re01 H (flip v l) hij hjk hik, ← q3Mask_flip_k H (flip v i) hjk hkl hjl, flip_comm v hil.symm]
      exact hle24 (flip (flip v i) l) j k i l
    · rw [← q3Mask_re00 H v hij hil, ← q3Mask_swap_jk H v hkl]; exact hle24 v j l i k
    · rw [← q3Mask_re00 H (flip v k) hij hil, ← q3Mask_re11 H v hjk hkl hjl]; exact hle24 (flip v k) j l i k
    · rw [← q3Mask_re01 H v hij hjl hil, ← q3Mask_swap_jk H (flip v i) hkl]; exact hle24 (flip v i) j l i k
    · rw [← q3Mask_re01 H (flip v k) hij hjl hil, ← q3Mask_re11 H (flip v i) hjk hkl hjl, flip_comm v hik.symm]
      exact hle24 (flip (flip v i) k) j l i k
    · rw [← q3Mask_re00 H v hik hil, ← q3Mask_re00 H v hjk hjl]; exact hle24 v k l i j
    · rw [← q3Mask_re00 H (flip v j) hik hil, ← q3Mask_re01 H v hjk hkl hjl]; exact hle24 (flip v j) k l i j
    · rw [← q3Mask_re01 H v hik hkl hil, ← q3Mask_re00 H (flip v i) hjk hjl]; exact hle24 (flip v i) k l i j
    · rw [← q3Mask_re01 H (flip v j) hik hkl hil, ← q3Mask_re01 H (flip v i) hjk hkl hjl, flip_comm v hij.symm]
      exact hle24 (flip (flip v i) j) k l i j
  unfold q2SosFaces
  by_cases ta0 : isTight ma0 = true
  swap
  · have hf := Bool.eq_false_iff.mpr ta0; have hi := isTight_inv_all ma0 (q3Mask_lt ..)
    have z1 := h0R (re00 md0) ma0 (q3Mask_lt ..) hf
    have z2 := h0R (re00 md1) (re21 ma0) (hre_lt ma0).1 (by rw [hi.2.2.2.1, hf])
    have z3 := h0R (re00 mc0) (re10 ma0) (hre_lt ma0).2.1 (by rw [hi.2.2.2.2.1, hf])
    have z4 := h0R (re00 mc1) (re11 ma0) (hre_lt ma0).2.2.1 (by rw [hi.2.2.2.2.2.1, hf])
    have z5 := h0R (re00 mb0) (re00 ma0) (hre_lt ma0).2.2.2.1 (by rw [hi.2.2.2.2.2.2.1, hf])
    have z6 := h0R (re00 mb1) (re01 ma0) (hre_lt ma0).2.2.2.2 (by rw [hi.2.2.2.2.2.2.2, hf])
    linarith [ha0.2 hf, ha1.1, hb0.1, hb1.1, hc0.1, hc1.1, hd0.1, hd1.1, hq2_all]
  by_cases ta1 : isTight ma1 = true
  swap
  · have hf := Bool.eq_false_iff.mpr ta1; have hi := isTight_inv_all ma1 (q3Mask_lt ..)
    have z1 := h0R (re01 md0) ma1 (q3Mask_lt ..) hf
    have z2 := h0R (re01 md1) (re21 ma1) (hre_lt ma1).1 (by rw [hi.2.2.2.1, hf])
    have z3 := h0R (re01 mc0) (re10 ma1) (hre_lt ma1).2.1 (by rw [hi.2.2.2.2.1, hf])
    have z4 := h0R (re01 mc1) (re11 ma1) (hre_lt ma1).2.2.1 (by rw [hi.2.2.2.2.2.1, hf])
    have z5 := h0R (re01 mb0) (re00 ma1) (hre_lt ma1).2.2.2.1 (by rw [hi.2.2.2.2.2.2.1, hf])
    have z6 := h0R (re01 mb1) (re01 ma1) (hre_lt ma1).2.2.2.2 (by rw [hi.2.2.2.2.2.2.2, hf])
    linarith [ha0.1, ha1.2 hf, hb0.1, hb1.1, hc0.1, hc1.1, hd0.1, hd1.1, hq2_all]
  by_cases tb0 : isTight mb0 = true
  swap
  · have hf := Bool.eq_false_iff.mpr tb0; have hi := isTight_inv_all mb0 (q3Mask_lt ..)
    have z1 := h0R (re10 md0) mb0 (q3Mask_lt ..) hf
    have z2 := h0R (re10 md1) (re21 mb0) (hre_lt mb0).1 (by rw [hi.2.2.2.1, hf])
    have z3 := h0R (re10 mc0) (re10 mb0) (hre_lt mb0).2.1 (by rw [hi.2.2.2.2.1, hf])
    have z4 := h0R (re10 mc1) (re11 mb0) (hre_lt mb0).2.2.1 (by rw [hi.2.2.2.2.2.1, hf])
    have z5 := h0L (re00 mb0) (re00 ma0) (hre_lt mb0).2.2.2.1 (by rw [hi.2.2.2.2.2.2.1, hf])
    have z6 := h0L (re01 mb0) (re00 ma1) (hre_lt mb0).2.2.2.2 (by rw [hi.2.2.2.2.2.2.2, hf])
    linarith [ha0.1, ha1.1, hb0.2 hf, hb1.1, hc0.1, hc1.1, hd0.1, hd1.1, hq2_all]
  by_cases tb1 : isTight mb1 = true
  swap
  · have hf := Bool.eq_false_iff.mpr tb1; have hi := isTight_inv_all mb1 (q3Mask_lt ..)
    have z1 := h0R (re11 md0) mb1 (q3Mask_lt ..) hf
    have z2 := h0R (re11 md1) (re21 mb1) (hre_lt mb1).1 (by rw [hi.2.2.2.1, hf])
    have z3 := h0R (re11 mc0) (re10 mb1) (hre_lt mb1).2.1 (by rw [hi.2.2.2.2.1, hf])
    have z4 := h0R (re11 mc1) (re11 mb1) (hre_lt mb1).2.2.1 (by rw [hi.2.2.2.2.2.1, hf])
    have z5 := h0L (re00 mb1) (re01 ma0) (hre_lt mb1).2.2.2.1 (by rw [hi.2.2.2.2.2.2.1, hf])
    have z6 := h0L (re01 mb1) (re01 ma1) (hre_lt mb1).2.2.2.2 (by rw [hi.2.2.2.2.2.2.2, hf])
    linarith [ha0.1, ha1.1, hb0.1, hb1.2 hf, hc0.1, hc1.1, hd0.1, hd1.1, hq2_all]
  by_cases tc0 : isTight mc0 = true
  swap
  · have hf := Bool.eq_false_iff.mpr tc0; have hi := isTight_inv_all mc0 (q3Mask_lt ..)
    have z1 := h0R md0 mc0 (q3Mask_lt ..) hf
    have z2 := h0R md1 (re21 mc0) (hre_lt mc0).1 (by rw [hi.2.2.2.1, hf])
    have z3 := h0L (re10 mc0) (re10 mb0) (hre_lt mc0).2.1 (by rw [hi.2.2.2.2.1, hf])
    have z4 := h0L (re11 mc0) (re10 mb1) (hre_lt mc0).2.2.1 (by rw [hi.2.2.2.2.2.1, hf])
    have z5 := h0L (re00 mc0) (re10 ma0) (hre_lt mc0).2.2.2.1 (by rw [hi.2.2.2.2.2.2.1, hf])
    have z6 := h0L (re01 mc0) (re10 ma1) (hre_lt mc0).2.2.2.2 (by rw [hi.2.2.2.2.2.2.2, hf])
    linarith [ha0.1, ha1.1, hb0.1, hb1.1, hc0.2 hf, hc1.1, hd0.1, hd1.1, hq2_all]
  by_cases tc1 : isTight mc1 = true
  swap
  · have hf := Bool.eq_false_iff.mpr tc1; have hi := isTight_inv_all mc1 (q3Mask_lt ..)
    have z1 := h0R (re21 md0) mc1 (q3Mask_lt ..) hf
    have z2 := h0R (re21 md1) (re21 mc1) (hre_lt mc1).1 (by rw [hi.2.2.2.1, hf])
    have z3 := h0L (re10 mc1) (re11 mb0) (hre_lt mc1).2.1 (by rw [hi.2.2.2.2.1, hf])
    have z4 := h0L (re11 mc1) (re11 mb1) (hre_lt mc1).2.2.1 (by rw [hi.2.2.2.2.2.1, hf])
    have z5 := h0L (re00 mc1) (re11 ma0) (hre_lt mc1).2.2.2.1 (by rw [hi.2.2.2.2.2.2.1, hf])
    have z6 := h0L (re01 mc1) (re11 ma1) (hre_lt mc1).2.2.2.2 (by rw [hi.2.2.2.2.2.2.2, hf])
    linarith [ha0.1, ha1.1, hb0.1, hb1.1, hc0.1, hc1.2 hf, hd0.1, hd1.1, hq2_all]
  by_cases td0 : isTight md0 = true
  swap
  · have hf := Bool.eq_false_iff.mpr td0; have hi := isTight_inv_all md0 (q3Mask_lt ..)
    have z1 := h0L md0 mc0 (q3Mask_lt ..) hf
    have z2 := h0L (re21 md0) mc1 (hre_lt md0).1 (by rw [hi.2.2.2.1, hf])
    have z3 := h0L (re10 md0) mb0 (hre_lt md0).2.1 (by rw [hi.2.2.2.2.1, hf])
    have z4 := h0L (re11 md0) mb1 (hre_lt md0).2.2.1 (by rw [hi.2.2.2.2.2.1, hf])
    have z5 := h0L (re00 md0) ma0 (hre_lt md0).2.2.2.1 (by rw [hi.2.2.2.2.2.2.1, hf])
    have z6 := h0L (re01 md0) ma1 (hre_lt md0).2.2.2.2 (by rw [hi.2.2.2.2.2.2.2, hf])
    linarith [ha0.1, ha1.1, hb0.1, hb1.1, hc0.1, hc1.1, hd0.2 hf, hd1.1, hq2_all]
  by_cases td1 : isTight md1 = true
  swap
  · have hf := Bool.eq_false_iff.mpr td1; have hi := isTight_inv_all md1 (q3Mask_lt ..)
    have z1 := h0L md1 (re21 mc0) (q3Mask_lt ..) hf
    have z2 := h0L (re21 md1) (re21 mc1) (hre_lt md1).1 (by rw [hi.2.2.2.1, hf])
    have z3 := h0L (re10 md1) (re21 mb0) (hre_lt md1).2.1 (by rw [hi.2.2.2.2.1, hf])
    have z4 := h0L (re11 md1) (re21 mb1) (hre_lt md1).2.2.1 (by rw [hi.2.2.2.2.2.1, hf])
    have z5 := h0L (re00 md1) (re21 ma0) (hre_lt md1).2.2.2.1 (by rw [hi.2.2.2.2.2.2.1, hf])
    have z6 := h0L (re01 md1) (re21 ma1) (hre_lt md1).2.2.2.2 (by rw [hi.2.2.2.2.2.2.2, hf])
    linarith [ha0.1, ha1.1, hb0.1, hb1.1, hc0.1, hc1.1, hd0.1, hd1.2 hf, hq2_all]
  exact absurd ⟨ta0, ta1, tb0, tb1, tc0, tc1, td0, td1⟩ hnt

private lemma q2Term_flip_p {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) {p q r s : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) :
    wDot (getW (q3Mask H (Function.update u p (!u p)) p q r))
         (getW (q3Mask H (Function.update u p (!u p)) p q s)) =
    wDot (getW (q3Mask H u p q r)) (getW (q3Mask H u p q s)) := by
  rw [q3Mask_flip_i H u hpq hqr hpr, q3Mask_flip_i H u hpq hqs hps]
  exact wDot_getW_d4FlipA _ _ (q3Mask_lt ..) (q3Mask_lt ..) (faceC0_q3Mask_eq H u p q r s)

private lemma q2Term_flip_q {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) {p q r s : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) :
    wDot (getW (q3Mask H (Function.update u q (!u q)) p q r))
         (getW (q3Mask H (Function.update u q (!u q)) p q s)) =
    wDot (getW (q3Mask H u p q r)) (getW (q3Mask H u p q s)) := by
  rw [q3Mask_flip_j H u hpq hqr hpr, q3Mask_flip_j H u hpq hqs hps]
  exact wDot_getW_d4FlipB _ _ (q3Mask_lt ..) (q3Mask_lt ..) (faceC0_q3Mask_eq H u p q r s)

private lemma q2Term_swap_pq {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) {p q r s : Fin n} (hpq : p ≠ q) :
    wDot (getW (q3Mask H u q p r)) (getW (q3Mask H u q p s)) =
    wDot (getW (q3Mask H u p q r)) (getW (q3Mask H u p q s)) := by
  rw [q3Mask_swap_ij H u hpq, q3Mask_swap_ij H u hpq]
  exact wDot_getW_d4SwapAB _ _ (q3Mask_lt ..) (q3Mask_lt ..) (faceC0_q3Mask_eq H u p q r s)

private lemma q2Term_swap_rs {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (u : Fin n → Bool) (p q r s : Fin n) :
    wDot (getW (q3Mask H u p q s)) (getW (q3Mask H u p q r)) =
    wDot (getW (q3Mask H u p q r)) (getW (q3Mask H u p q s)) :=
  wDot_getW_comm _ _ (q3Mask_lt ..) (q3Mask_lt ..) (faceC0_q3Mask_eq H u p q s r)

private def allTightQ4 {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j k l : Fin n) : Prop :=
  let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
  isTight (q3Mask H v j k l) = true ∧ isTight (q3Mask H (flip v i) j k l) = true ∧
  isTight (q3Mask H v i k l) = true ∧ isTight (q3Mask H (flip v j) i k l) = true ∧
  isTight (q3Mask H v i j l) = true ∧ isTight (q3Mask H (flip v k) i j l) = true ∧
  isTight (q3Mask H v i j k) = true ∧ isTight (q3Mask H (flip v l) i j k) = true

private lemma scoreQ4_flip_i {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (ht : allTightQ4 H v i j k l) :
    scoreQ4 H (Function.update v i (!v i)) i j k l = scoreQ4 H v i j k l ∧
    allTightQ4 H (Function.update v i (!v i)) i j k l := by
  rcases ht with ⟨ta0, ta1, tb0, tb1, tc0, tc1, td0, td1⟩
  have h1 : ∀ u, q3Mask H (Function.update u i (!u i)) i k l = d4FlipA (q3Mask H u i k l) :=
    fun u => q3Mask_flip_i H u hik hkl hil
  have h2 : ∀ u, q3Mask H (Function.update u i (!u i)) i j l = d4FlipA (q3Mask H u i j l) :=
    fun u => q3Mask_flip_i H u hij hjl hil
  have h3 : ∀ u, q3Mask H (Function.update u i (!u i)) i j k = d4FlipA (q3Mask H u i j k) :=
    fun u => q3Mask_flip_i H u hij hjk hik
  have hinv_b0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tb0
  have hinv_b1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tb1
  have hinv_c0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tc0
  have hinv_c1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tc1
  have hinv_d0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td0
  have hinv_d1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td1
  have hfl : ∀ r, r ≠ i → Function.update (Function.update (Function.update v i (!v i)) r (!Function.update v i (!v i) r)) i (!Function.update (Function.update v i (!v i)) r (!Function.update v i (!v i) r) i) = Function.update v r (!v r) := by
    intro r hri; rw [flip_comm _ hri.symm, flip_invol]
  constructor
  · unfold scoreQ4 q2SosQ4; dsimp only
    simp only [
      q2Term_flip_p H _ hij hik hil hjk hjl,
      q2Term_flip_p H _ hik hij hil hjk.symm hkl,
      q2Term_flip_p H _ hil hij hik hjl.symm hkl.symm]
    simp only [flip_invol v i, hfl j hij.symm, hfl k hik.symm, hfl l hil.symm,
      flip_comm v hij, flip_comm v hik, flip_comm v hil,
      flip_comm (Function.update v j (!v j)) hik, flip_comm (Function.update v k (!v k)) hil,
      flip_comm (Function.update v j (!v j)) hil]
    simp only [
      q2Term_flip_p H _ hij hik hil hjk hjl,
      q2Term_flip_p H _ hik hij hil hjk.symm hkl,
      q2Term_flip_p H _ hil hij hik hjl.symm hkl.symm]
    simp only [h1, h2, h3, hinv_b0.1, hinv_b1.1, hinv_c0.1, hinv_c1.1, hinv_d0.1, hinv_d1.1]
    ring
  · unfold allTightQ4; dsimp only
    simp only [flip_invol v i, flip_comm v hij, flip_comm v hik, flip_comm v hil,
      h1, h2, h3, (isTight_inv_all _ (q3Mask_lt ..)).1]
    exact ⟨ta1, ta0, tb0, tb1, tc0, tc1, td0, td1⟩

private lemma scoreQ4_flip_j {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (ht : allTightQ4 H v i j k l) :
    scoreQ4 H (Function.update v j (!v j)) i j k l = scoreQ4 H v i j k l ∧
    allTightQ4 H (Function.update v j (!v j)) i j k l := by
  rcases ht with ⟨ta0, ta1, tb0, tb1, tc0, tc1, td0, td1⟩
  have h1 : ∀ u, q3Mask H (Function.update u j (!u j)) j k l = d4FlipA (q3Mask H u j k l) :=
    fun u => q3Mask_flip_i H u hjk hkl hjl
  have h2 : ∀ u, q3Mask H (Function.update u j (!u j)) i j l = d4FlipB (q3Mask H u i j l) :=
    fun u => q3Mask_flip_j H u hij hjl hil
  have h3 : ∀ u, q3Mask H (Function.update u j (!u j)) i j k = d4FlipB (q3Mask H u i j k) :=
    fun u => q3Mask_flip_j H u hij hjk hik
  have hinv_a0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) ta0
  have hinv_a1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) ta1
  have hinv_c0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tc0
  have hinv_c1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tc1
  have hinv_d0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td0
  have hinv_d1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td1
  have hfl : ∀ r, r ≠ j → Function.update (Function.update (Function.update v j (!v j)) r (!Function.update v j (!v j) r)) j (!Function.update (Function.update v j (!v j)) r (!Function.update v j (!v j) r) j) = Function.update v r (!v r) := by
    intro r hrj; rw [flip_comm _ hrj.symm, flip_invol]
  constructor
  · unfold scoreQ4 q2SosQ4; dsimp only
    simp only [
      q2Term_flip_q H _ hij hik hil hjk hjl,
      q2Term_flip_p H _ hjk hij.symm hjl hik.symm hkl,
      q2Term_flip_p H _ hjl hij.symm hjk hil.symm hkl.symm]
    simp only [flip_invol _ j, hfl i hij, hfl k hjk.symm, hfl l hjl.symm,
      flip_comm v hij.symm, flip_comm v hjk, flip_comm v hjl,
      flip_comm (Function.update v i (!v i)) hjk, flip_comm (Function.update v i (!v i)) hjl,
      flip_comm (Function.update v k (!v k)) hjl]
    simp only [
      q2Term_flip_q H _ hij hik hil hjk hjl,
      q2Term_flip_p H _ hjk hij.symm hjl hik.symm hkl,
      q2Term_flip_p H _ hjl hij.symm hjk hil.symm hkl.symm]
    simp only [h1, h2, h3, hinv_a0.1, hinv_a1.1, hinv_c0.2.1, hinv_c1.2.1, hinv_d0.2.1, hinv_d1.2.1]
    ring
  · unfold allTightQ4; dsimp only
    simp only [flip_invol v j, flip_comm v hij.symm, flip_comm v hjk, flip_comm v hjl,
      h1, h2, h3, (isTight_inv_all _ (q3Mask_lt ..)).1, (isTight_inv_all _ (q3Mask_lt ..)).2.1]
    exact ⟨ta0, ta1, tb1, tb0, tc0, tc1, td0, td1⟩

private lemma scoreQ4_flip_k {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (ht : allTightQ4 H v i j k l) :
    scoreQ4 H (Function.update v k (!v k)) i j k l = scoreQ4 H v i j k l ∧
    allTightQ4 H (Function.update v k (!v k)) i j k l := by
  rcases ht with ⟨ta0, ta1, tb0, tb1, tc0, tc1, td0, td1⟩
  have h1 : ∀ u, q3Mask H (Function.update u k (!u k)) j k l = d4FlipB (q3Mask H u j k l) :=
    fun u => q3Mask_flip_j H u hjk hkl hjl
  have h2 : ∀ u, q3Mask H (Function.update u k (!u k)) i k l = d4FlipB (q3Mask H u i k l) :=
    fun u => q3Mask_flip_j H u hik hkl hil
  have h3 : ∀ u, q3Mask H (Function.update u k (!u k)) i j k = re21 (q3Mask H u i j k) :=
    fun u => q3Mask_flip_k H u hij hjk hik
  have hinv_a0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) ta0
  have hinv_a1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) ta1
  have hinv_b0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tb0
  have hinv_b1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tb1
  have hinv_d0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td0
  have hinv_d1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td1
  have hfl : ∀ r, r ≠ k → Function.update (Function.update (Function.update v k (!v k)) r (!Function.update v k (!v k) r)) k (!Function.update (Function.update v k (!v k)) r (!Function.update v k (!v k) r) k) = Function.update v r (!v r) := by
    intro r hrk; rw [flip_comm _ hrk.symm, flip_invol]
  constructor
  · unfold scoreQ4 q2SosQ4; dsimp only
    simp only [
      q2Term_flip_q H _ hik hij hil hjk.symm hkl,
      q2Term_flip_q H _ hjk hij.symm hjl hik.symm hkl,
      q2Term_flip_p H _ hkl hik.symm hjk.symm hil.symm hjl.symm]
    simp only [flip_invol _ k, hfl i hik, hfl j hjk, hfl l hkl.symm,
      flip_comm v hik.symm, flip_comm v hjk.symm, flip_comm v hkl,
      flip_comm (Function.update v i (!v i)) hkl, flip_comm (Function.update v j (!v j)) hkl,
      flip_comm (Function.update v i (!v i)) hjk.symm]
    simp only [
      q2Term_flip_q H _ hik hij hil hjk.symm hkl,
      q2Term_flip_q H _ hjk hij.symm hjl hik.symm hkl,
      q2Term_flip_p H _ hkl hik.symm hjk.symm hil.symm hjl.symm]
    simp only [h1, h2, h3, hinv_a0.2.1, hinv_a1.2.1, hinv_b0.2.1, hinv_b1.2.1, hinv_d0.2.2.2.1, hinv_d1.2.2.2.1]
    ring
  · unfold allTightQ4; dsimp only
    simp only [flip_invol v k, flip_comm v hik.symm, flip_comm v hjk.symm, flip_comm v hkl,
      h1, h2, h3, (isTight_inv_all _ (q3Mask_lt ..)).2.1, (isTight_inv_all _ (q3Mask_lt ..)).2.2.2.1]
    exact ⟨ta0, ta1, tb0, tb1, tc1, tc0, td0, td1⟩

private lemma scoreQ4_swap_ij {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (ht : allTightQ4 H v i j k l) :
    scoreQ4 H v j i k l = scoreQ4 H v i j k l ∧ allTightQ4 H v j i k l := by
  rcases ht with ⟨ta0, ta1, tb0, tb1, tc0, tc1, td0, td1⟩
  have h1 : ∀ u, q3Mask H u j i l = d4SwapAB (q3Mask H u i j l) := fun u => q3Mask_swap_ij H u hij
  have h2 : ∀ u, q3Mask H u j i k = d4SwapAB (q3Mask H u i j k) := fun u => q3Mask_swap_ij H u hij
  have hinv_c0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tc0
  have hinv_c1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) tc1
  have hinv_d0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td0
  have hinv_d1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td1
  constructor
  · unfold scoreQ4 q2SosQ4; dsimp only
    simp only [q2Term_swap_pq H _ hij, q2Term_swap_rs H _ k l i j, flip_comm v hij.symm]
    simp only [h1, h2, hinv_c0.2.2.1, hinv_c1.2.2.1, hinv_d0.2.2.1, hinv_d1.2.2.1]
    ring
  · unfold allTightQ4; dsimp only
    simp only [h1, h2, (isTight_inv_all _ (q3Mask_lt ..)).2.2.1]
    exact ⟨tb0, tb1, ta0, ta1, tc0, tc1, td0, td1⟩

private lemma scoreQ4_swap_jk {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (ht : allTightQ4 H v i j k l) :
    scoreQ4 H v i k j l = scoreQ4 H v i j k l ∧ allTightQ4 H v i k j l := by
  rcases ht with ⟨ta0, ta1, tb0, tb1, tc0, tc1, td0, td1⟩
  have h1 : ∀ u, q3Mask H u k j l = d4SwapAB (q3Mask H u j k l) := fun u => q3Mask_swap_ij H u hjk
  have h2 : ∀ u, q3Mask H u i k j = re10 (q3Mask H u i j k) := fun u => q3Mask_swap_jk H u hjk
  have hinv_a0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) ta0
  have hinv_a1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) ta1
  have hinv_d0 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td0
  have hinv_d1 := scoreQ3Exact_inv_tight _ (q3Mask_lt ..) td1
  constructor
  · unfold scoreQ4 q2SosQ4; dsimp only
    simp only [q2Term_swap_pq H _ hjk, q2Term_swap_rs H _ i l j k, flip_comm v hjk.symm]
    simp only [h1, h2, hinv_a0.2.2.1, hinv_a1.2.2.1, hinv_d0.2.2.2.2, hinv_d1.2.2.2.2]
    ring
  · unfold allTightQ4; dsimp only
    simp only [h1, h2, (isTight_inv_all _ (q3Mask_lt ..)).2.2.1, (isTight_inv_all _ (q3Mask_lt ..)).2.2.2.2.1]
    exact ⟨ta0, ta1, tc0, tc1, tb0, tb1, td0, td1⟩

private lemma scoreQ4_applyWord {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (w : List ℕ) (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (ht : allTightQ4 H v i j k l) :
    ∃ (v' : Fin n → Bool) (i' j' k' : Fin n),
      i' ≠ j' ∧ i' ≠ k' ∧ i' ≠ l ∧ j' ≠ k' ∧ j' ≠ l ∧ k' ≠ l ∧
      q3Mask H v' i' j' k' = applyWordQ3 w (q3Mask H v i j k) ∧
      scoreQ4 H v' i' j' k' l = scoreQ4 H v i j k l ∧
      allTightQ4 H v' i' j' k' l := by
  induction w generalizing v i j k with
  | nil => exact ⟨v, i, j, k, hij, hik, hil, hjk, hjl, hkl, rfl, rfl, ht⟩
  | cons g gs ih =>
    simp only [applyWordQ3, List.foldl_cons]
    match g with
    | 0 =>
      have ⟨hs, ht'⟩ := scoreQ4_flip_i H v hij hik hil hjk hjl hkl ht
      obtain ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc, hta⟩ :=
        ih (Function.update v i (!v i)) hij hik hil hjk hjl hkl ht'
      rw [q3Mask_flip_i H v hij hjk hik] at hm
      exact ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc.trans hs, hta⟩
    | 1 =>
      have ⟨hs, ht'⟩ := scoreQ4_flip_j H v hij hik hil hjk hjl hkl ht
      obtain ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc, hta⟩ :=
        ih (Function.update v j (!v j)) hij hik hil hjk hjl hkl ht'
      rw [q3Mask_flip_j H v hij hjk hik] at hm
      exact ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc.trans hs, hta⟩
    | 2 =>
      have ⟨hs, ht'⟩ := scoreQ4_flip_k H v hij hik hil hjk hjl hkl ht
      obtain ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc, hta⟩ :=
        ih (Function.update v k (!v k)) hij hik hil hjk hjl hkl ht'
      rw [q3Mask_flip_k H v hij hjk hik] at hm
      exact ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc.trans hs, hta⟩
    | 3 =>
      have ⟨hs, ht'⟩ := scoreQ4_swap_ij H v hij hik hil hjk hjl hkl ht
      obtain ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc, hta⟩ :=
        ih v hij.symm hjk hjl hik hil hkl ht'
      rw [q3Mask_swap_ij H v hij] at hm
      exact ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc.trans hs, hta⟩
    | _ + 4 =>
      have ⟨hs, ht'⟩ := scoreQ4_swap_jk H v hij hik hil hjk hjl hkl ht
      obtain ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc, hta⟩ :=
        ih v hik hij hil hjk.symm hkl hjl ht'
      rw [q3Mask_swap_jk H v hjk] at hm
      exact ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc.trans hs, hta⟩

private lemma q4_backtrack_sound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (ht : allTightQ4 H v i j k l)
    (hchk : checkTightFor (q3Mask H v i j k) = true) :
    scoreQ4 H v i j k l ≤ 52357504200 := by
  rcases ht with ⟨ta0, ta1, tb0, tb1, tc0, tc1, td0, td1⟩
  let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
  let v0000 := v
  let v1000 := flip v i
  let v0100 := flip v j
  let v0010 := flip v k
  let v0001 := flip v l
  let v1100 := flip v1000 j
  let v1010 := flip v1000 k
  let v1001 := flip v1000 l
  let v0110 := flip v0100 k
  let v0101 := flip v0100 l
  let v0011 := flip v0010 l
  let v1110 := flip v1100 k
  let v1101 := flip v1100 l
  let v1011 := flip v1010 l
  let v0111 := flip v0110 l
  let v1111 := flip v1110 l
  let e : ℕ → ℕ := fun m => match m with
    | 0 => if H.Adj v0000 v0001 then 1 else 0
    | 1 => if H.Adj v0000 v0010 then 1 else 0
    | 2 => if H.Adj v0000 v0100 then 1 else 0
    | 3 => if H.Adj v0000 v1000 then 1 else 0
    | 4 => if H.Adj v0001 v0011 then 1 else 0
    | 5 => if H.Adj v0001 v0101 then 1 else 0
    | 6 => if H.Adj v0001 v1001 then 1 else 0
    | 7 => if H.Adj v0010 v0011 then 1 else 0
    | 8 => if H.Adj v0010 v0110 then 1 else 0
    | 9 => if H.Adj v0010 v1010 then 1 else 0
    | 10 => if H.Adj v0011 v0111 then 1 else 0
    | 11 => if H.Adj v0011 v1011 then 1 else 0
    | 12 => if H.Adj v0100 v0101 then 1 else 0
    | 13 => if H.Adj v0100 v0110 then 1 else 0
    | 14 => if H.Adj v0100 v1100 then 1 else 0
    | 15 => if H.Adj v0101 v0111 then 1 else 0
    | 16 => if H.Adj v0101 v1101 then 1 else 0
    | 17 => if H.Adj v0110 v0111 then 1 else 0
    | 18 => if H.Adj v0110 v1110 then 1 else 0
    | 19 => if H.Adj v0111 v1111 then 1 else 0
    | 20 => if H.Adj v1000 v1001 then 1 else 0
    | 21 => if H.Adj v1000 v1010 then 1 else 0
    | 22 => if H.Adj v1000 v1100 then 1 else 0
    | 23 => if H.Adj v1001 v1011 then 1 else 0
    | 24 => if H.Adj v1001 v1101 then 1 else 0
    | 25 => if H.Adj v1010 v1011 then 1 else 0
    | 26 => if H.Adj v1010 v1110 then 1 else 0
    | 27 => if H.Adj v1011 v1111 then 1 else 0
    | 28 => if H.Adj v1100 v1101 then 1 else 0
    | 29 => if H.Adj v1100 v1110 then 1 else 0
    | 30 => if H.Adj v1101 v1111 then 1 else 0
    | 31 => if H.Adj v1110 v1111 then 1 else 0
    | _ => 0
  have h10 : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun p _ => by split_ifs <;> omega
  have he : ∀ idx : Fin 32, e idx.val ≤ 1 := by
    intro idx; fin_cases idx <;> exact h10 _
  have hmul : ∀ (p : Prop) [Decidable p] (c : ℕ), (if p then 1 else 0) * c = if p then c else 0 := by
    intro p _ c; split_ifs <;> omega
  have hma0_eq : q3Mask H v j k l =
      e 2 * 1 + e 5 * 2 + e 8 * 4 + e 10 * 8 + e 1 * 16 + e 4 * 32 + e 13 * 64 + e 15 * 128 +
      e 0 * 256 + e 7 * 512 + e 12 * 1024 + e 17 * 2048 := by
    unfold q3Mask; dsimp only [e, v0000, v0001, v0010, v0011, v0100, v0101, v0110, v0111, v1000, v1001, v1010, v1011, v1100, v1101, v1110, v1111, flip]; simp only [hmul]
  have hma1_eq : q3Mask H (flip v i) j k l =
      e 22 * 1 + e 24 * 2 + e 26 * 4 + e 27 * 8 + e 21 * 16 + e 23 * 32 + e 29 * 64 + e 30 * 128 +
      e 20 * 256 + e 25 * 512 + e 28 * 1024 + e 31 * 2048 := by
    unfold q3Mask; dsimp only [e, v0000, v0001, v0010, v0011, v0100, v0101, v0110, v0111, v1000, v1001, v1010, v1011, v1100, v1101, v1110, v1111, flip]; simp only [hmul]
  have hmb0_eq : q3Mask H v i k l =
      e 3 * 1 + e 6 * 2 + e 9 * 4 + e 11 * 8 + e 1 * 16 + e 4 * 32 + e 21 * 64 + e 23 * 128 +
      e 0 * 256 + e 7 * 512 + e 20 * 1024 + e 25 * 2048 := by
    unfold q3Mask; dsimp only [e, v0000, v0001, v0010, v0011, v0100, v0101, v0110, v0111, v1000, v1001, v1010, v1011, v1100, v1101, v1110, v1111, flip]; simp only [hmul]
  have hmb1_eq : q3Mask H (flip v j) i k l =
      e 14 * 1 + e 16 * 2 + e 18 * 4 + e 19 * 8 + e 13 * 16 + e 15 * 32 + e 29 * 64 + e 30 * 128 +
      e 12 * 256 + e 17 * 512 + e 28 * 1024 + e 31 * 2048 := by
    unfold q3Mask; dsimp only [e, v0000, v0001, v0010, v0011, v0100, v0101, v0110, v0111, v1000, v1001, v1010, v1011, v1100, v1101, v1110, v1111, flip]
    simp only [hmul, flip_comm v hij.symm]
  have hmc0_eq : q3Mask H v i j l =
      e 3 * 1 + e 6 * 2 + e 14 * 4 + e 16 * 8 + e 2 * 16 + e 5 * 32 + e 22 * 64 + e 24 * 128 +
      e 0 * 256 + e 12 * 512 + e 20 * 1024 + e 28 * 2048 := by
    unfold q3Mask; dsimp only [e, v0000, v0001, v0010, v0011, v0100, v0101, v0110, v0111, v1000, v1001, v1010, v1011, v1100, v1101, v1110, v1111, flip]; simp only [hmul]
  have hmc1_eq : q3Mask H (flip v k) i j l =
      e 9 * 1 + e 11 * 2 + e 18 * 4 + e 19 * 8 + e 8 * 16 + e 10 * 32 + e 26 * 64 + e 27 * 128 +
      e 7 * 256 + e 17 * 512 + e 25 * 1024 + e 31 * 2048 := by
    unfold q3Mask; dsimp only [e, v0000, v0001, v0010, v0011, v0100, v0101, v0110, v0111, v1000, v1001, v1010, v1011, v1100, v1101, v1110, v1111, flip]
    simp only [hmul, flip_comm v hik.symm, flip_comm v hjk.symm, flip_comm (Function.update v i (!v i)) hjk.symm]
  have hmd0_eq : q3Mask H v i j k =
      e 3 * 1 + e 9 * 2 + e 14 * 4 + e 18 * 8 + e 2 * 16 + e 8 * 32 + e 22 * 64 + e 26 * 128 +
      e 1 * 256 + e 13 * 512 + e 21 * 1024 + e 29 * 2048 := by
    unfold q3Mask; dsimp only [e, v0000, v0001, v0010, v0011, v0100, v0101, v0110, v0111, v1000, v1001, v1010, v1011, v1100, v1101, v1110, v1111, flip]; simp only [hmul]
  have hmd1_eq : q3Mask H (flip v l) i j k =
      e 6 * 1 + e 11 * 2 + e 16 * 4 + e 19 * 8 + e 5 * 16 + e 10 * 32 + e 24 * 64 + e 27 * 128 +
      e 4 * 256 + e 15 * 512 + e 23 * 1024 + e 30 * 2048 := by
    unfold q3Mask; dsimp only [e, v0000, v0001, v0010, v0011, v0100, v0101, v0110, v0111, v1000, v1001, v1010, v1011, v1100, v1101, v1110, v1111, flip]
    simp only [hmul, flip_comm v hil.symm, flip_comm v hjl.symm, flip_comm v hkl.symm,
      flip_comm (Function.update v i (!v i)) hjl.symm, flip_comm (Function.update v i (!v i)) hkl.symm,
      flip_comm (Function.update v j (!v j)) hkl.symm, flip_comm (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) hkl.symm]
  have hm := q4_bits_match (fun idx => e idx.val) he
  dsimp only at hm
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hm
  rw [← hma0_eq, ← hma1_eq, ← hmb0_eq, ← hmb1_eq, ← hmc0_eq, ← hmc1_eq, ← hmd0_eq, ← hmd1_eq] at hm
  rcases hm with ⟨hfc_cd, hfb_bc, hfc_bd, hfa_ab, hfb_ac, hfc_ad,
    hp9_d1, hp9_c1, hp9_b1, hp9_a1, hb_d1, hb_c1, hb_b1, hb_a1, hbits3⟩
  set ma0 := q3Mask H v j k l;          set ma1 := q3Mask H (flip v i) j k l
  set mb0 := q3Mask H v i k l;          set mb1 := q3Mask H (flip v j) i k l
  set mc0 := q3Mask H v i j l;          set mc1 := q3Mask H (flip v k) i j l
  set md0 := q3Mask H v i j k;          set md1 := q3Mask H (flip v l) i j k
  have hmc0_mem : mc0 ∈ byC0 (faceC0 md0) := by rw [← hfc_cd]; exact (mem_lists_of_tight mc0 (q3Mask_lt ..) tc0).1
  have hmb0_mem : mb0 ∈ byB0C0 (faceB0 mc0 * 16 + faceB0 md0) := by
    rw [← hfb_bc, ← hfc_bd]; exact (mem_lists_of_tight mb0 (q3Mask_lt ..) tb0).2.1
  have hma0_mem : ma0 ∈ byA0B0C0 (faceA0 mb0 * 256 + faceA0 mc0 * 16 + faceA0 md0) := by
    rw [← hfa_ab, ← hfb_ac, ← hfc_ad]; exact (mem_lists_of_tight ma0 (q3Mask_lt ..) ta0).2.2.1
  have hd1_vp9 : isValidP9 (toP9 md1) = true := (mem_lists_of_tight md1 (q3Mask_lt ..) td1).2.2.2.1
  have hc1_vp9 : isValidP9 (toP9 mc1) = true := (mem_lists_of_tight mc1 (q3Mask_lt ..) tc1).2.2.2.1
  have hb1_vp9 : isValidP9 (toP9 mb1) = true := (mem_lists_of_tight mb1 (q3Mask_lt ..) tb1).2.2.2.1
  have ha1_vp9 : isValidP9 (toP9 ma1) = true := (mem_lists_of_tight ma1 (q3Mask_lt ..) ta1).2.2.2.1
  have hd1_b3 : e 19 + e 27 * 2 + e 30 * 4 ∈ p9ToBits3 (toP9 md1) := by
    rw [← hbits3]; exact (mem_lists_of_tight md1 (q3Mask_lt ..) td1).2.2.2.2.1
  unfold checkTightFor checkTightForList at hchk
  have h1 := List.all_eq_true.mp hchk mc0 hmc0_mem
  have h2 := List.all_eq_true.mp h1 mb0 hmb0_mem
  have h3 := List.all_eq_true.mp h2 ma0 hma0_mem
  dsimp only at h3
  rw [hp9_d1, hp9_c1, hp9_b1, hp9_a1, hd1_vp9, hc1_vp9, hb1_vp9, ha1_vp9] at h3
  simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false] at h3
  have h4 := List.all_eq_true.mp h3 (e 19 + e 27 * 2 + e 30 * 4) hd1_b3
  have hbits3_u : ∀ a b c : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 →
      (a + b * 2 + c * 4) % 2 = a ∧ ((a + b * 2 + c * 4) / 2) % 2 = b ∧ ((a + b * 2 + c * 4) / 4) % 2 = c := by
    intro a b c ha hb hc; omega
  have ⟨hb0_eq, hb1_eq, hb2_eq⟩ := hbits3_u (e 19) (e 27) (e 30) (he 19) (he 27) (he 30)
  rw [hb0_eq, hb1_eq, hb2_eq] at h4
  have h5 : checkBit4 ma0 mb0 mc0 md0
      (extA1Base (embD0 md0 + embC0New mc0 + embB0New mb0 + embA0New ma0))
      (extB1Base (embD0 md0 + embC0New mc0 + embB0New mb0 + embA0New ma0))
      (extC1Base (embD0 md0 + embC0New mc0 + embB0New mb0 + embA0New ma0))
      (extD1Base (embD0 md0 + embC0New mc0 + embB0New mb0 + embA0New ma0))
      (e 19) (e 27) (e 30) (e 31) = true := by
    simp only [Bool.and_eq_true] at h4
    have h31_le : e 31 ≤ 1 := he 31
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h31_le with h31 | h31
    · rw [h31]; exact h4.1
    · rw [h31]; exact h4.2
  unfold checkBit4 at h5
  dsimp only at h5
  rw [hb_c1, hb_b1, hb_a1, hb_d1, tc1, tb1, ta1] at h5
  simp only [ite_true, decide_eq_true_eq] at h5
  unfold scoreQ4Faces at h5
  unfold scoreQ4
  rw [q2SosQ4_eq_faces H v hij hik hil hjk hjl hkl]
  dsimp only
  rw [← getScoreQ3_eq_exact ma0 (q3Mask_lt ..) ta0, ← getScoreQ3_eq_exact ma1 (q3Mask_lt ..) ta1,
      ← getScoreQ3_eq_exact mb0 (q3Mask_lt ..) tb0, ← getScoreQ3_eq_exact mb1 (q3Mask_lt ..) tb1,
      ← getScoreQ3_eq_exact mc0 (q3Mask_lt ..) tc0, ← getScoreQ3_eq_exact mc1 (q3Mask_lt ..) tc1,
      ← getScoreQ3_eq_exact md0 (q3Mask_lt ..) td0, ← getScoreQ3_eq_exact md1 (q3Mask_lt ..) td1]
  linarith only [h5]

private lemma scoreQ4_le_global {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (v : Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    scoreQ4 H v i j k l ≤ 52358192092 := by
  by_cases ht : allTightQ4 H v i j k l
  · obtain ⟨v', i', j', k', h1, h2, h3, h4, h5, h6, hm, hsc, hta⟩ :=
      scoreQ4_applyWord H (canonWordQ3 (q3Mask H v i j k)) v hij hik hil hjk hjl hkl ht
    have hrep : isTightRep (q3Mask H v' i' j' k') = true := by
      rw [hm]; exact (mem_lists_of_tight _ (q3Mask_lt ..) ht.2.2.2.2.2.2.1).2.2.2.2.2
    have hle := q4_backtrack_sound H v' h1 h2 h3 h4 h5 h6 hta (checkTightFor_of_rep _ hrep)
    linarith
  · exact scoreQ4_le_nontight H hfree v hij hik hil hjk hjl hkl ht



/- #### Part Q4-C: Global Double-Counting & Q_4 Flag-Algebra Density Bound (`< 606 / 1000`) -/

private lemma etQ4_eq_edgeTerm (e a1 b1 c1 a2 b2 c2 : Bool) :
    etQ4 (if e then 1 else 0) (if a1 then 1 else 0) (if b1 then 1 else 0) (if c1 then 1 else 0)
         (if a2 then 1 else 0) (if b2 then 1 else 0) (if c2 then 1 else 0) =
    edgeTerm M0_q4 M1_q4 e a1 b1 c1 a2 b2 c2 := by
  unfold etQ4 edgeTerm flagIdx
  cases e <;> cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2 <;> rfl

private lemma act3_eq_flip {n : ℕ} (v : Fin n → Bool) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
    let act (a b c : Bool) :=
      let v1 := if a then flip v i else v
      let v2 := if b then flip v1 j else v1
      if c then flip v2 k else v2
    (∀ a b c, flip (act a b c) i = act (!a) b c) ∧
    (∀ a b c, flip (act a b c) j = act a (!b) c) ∧
    (∀ a b c, flip (act a b c) k = act a b (!c)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> (
    intro a b c; funext r
    cases a <;> cases b <;> cases c <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Function.update_apply]
    all_goals (split_ifs <;> simp_all))

private lemma scoreQ3Exact_eq_q3 {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
    let act (a b c : Bool) :=
      let v1 := if a then flip v i else v
      let v2 := if b then flip v1 j else v1
      if c then flip v2 k else v2
    let g (u : Fin n → Bool) (r s t : Fin n) : ℤ :=
      225000000 * (if H.Adj u (flip u r) then (1 : ℤ) else 0) + eTerm H M0_q4 M1_q4 u r s t
    scoreQ3Exact (q3Mask H v i j k) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        (g (act a b c) i j k + g (act a b c) i k j + g (act a b c) j i k +
         g (act a b c) j k i + g (act a b c) k i j + g (act a b c) k j i) := by
  intro flip act g
  dsimp only [g]
  have ⟨hfi, hfj, hfk⟩ := act3_eq_flip v hij hjk hik
  change ∀ a b c, Function.update (act a b c) i (!(act a b c) i) = act (!a) b c at hfi
  change ∀ a b c, Function.update (act a b c) j (!(act a b c) j) = act a (!b) c at hfj
  change ∀ a b c, Function.update (act a b c) k (!(act a b c) k) = act a b (!c) at hfk
  have hadj_sym : ∀ u r, H.Adj (flip u r) (flip (flip u r) r) ↔ H.Adj u (flip u r) := by
    intro u r; dsimp only [flip]; rw [flip_invol]; exact SimpleGraph.adj_comm H _ _
  have hM0_sym : ∀ a b, a < 8 → b < 8 → M0_q4 a b = M0_q4 b a := fun a b ha hb => M0_q4_sym ⟨a, ha⟩ ⟨b, hb⟩
  have hM1_sym : ∀ a b, a < 8 → b < 8 → M1_q4 a b = M1_q4 b a := fun a b ha hb => M1_q4_sym ⟨a, ha⟩ ⟨b, hb⟩
  have hM0_swap : ∀ a b, a < 8 → b < 8 → M0_q4 (swapIdx a) (swapIdx b) = M0_q4 a b :=
    fun a b ha hb => M0_q4_swap ⟨a, ha⟩ ⟨b, hb⟩
  have hM1_swap : ∀ a b, a < 8 → b < 8 → M1_q4 (swapIdx a) (swapIdx b) = M1_q4 a b :=
    fun a b ha hb => M1_q4_swap ⟨a, ha⟩ ⟨b, hb⟩
  have hec : ∀ u r s t, eTerm H M0_q4 M1_q4 u r t s = eTerm H M0_q4 M1_q4 u r s t :=
    fun u r s t => eTerm_comm H M0_q4 M1_q4 hM0_sym hM1_sym u r s t
  have hef : ∀ u r s t, r ≠ s → r ≠ t → eTerm H M0_q4 M1_q4 (flip u r) r s t = eTerm H M0_q4 M1_q4 u r s t :=
    fun u r s t hrs hrt => eTerm_flip H M0_q4 M1_q4 hM0_swap hM1_swap u hrs hrt
  -- Express scoreQ3Exact (q3Mask H v i j k) using edgeTerm:
  let i00 := decide (H.Adj (act false false false) (act true  false false))
  let i01 := decide (H.Adj (act false false true)  (act true  false true))
  let i10 := decide (H.Adj (act false true  false) (act true  true  false))
  let i11 := decide (H.Adj (act false true  true)  (act true  true  true))
  let j00 := decide (H.Adj (act false false false) (act false true  false))
  let j01 := decide (H.Adj (act false false true)  (act false true  true))
  let j10 := decide (H.Adj (act true  false false) (act true  true  false))
  let j11 := decide (H.Adj (act true  false true)  (act true  true  true))
  let k00 := decide (H.Adj (act false false false) (act false false true))
  let k01 := decide (H.Adj (act false true  false) (act false true  true))
  let k10 := decide (H.Adj (act true  false false) (act true  false true))
  let k11 := decide (H.Adj (act true  true  false) (act true  true  true))
  have hmask_lhs : scoreQ3Exact (q3Mask H v i j k) =
      4 * (225000000 * ((if i00 then (1 : ℤ) else 0) + (if i01 then 1 else 0) +
          (if i10 then 1 else 0) + (if i11 then 1 else 0) + (if j00 then 1 else 0) +
          (if j01 then 1 else 0) + (if j10 then 1 else 0) + (if j11 then 1 else 0) +
          (if k00 then 1 else 0) + (if k01 then 1 else 0) + (if k10 then 1 else 0) +
          (if k11 then 1 else 0)) +
        (edgeTerm M0_q4 M1_q4 i00 j00 j10 i10 k00 k10 i01 +
         edgeTerm M0_q4 M1_q4 i01 j01 j11 i11 k00 k10 i00 +
         edgeTerm M0_q4 M1_q4 i10 j00 j10 i00 k01 k11 i11 +
         edgeTerm M0_q4 M1_q4 i11 j01 j11 i01 k01 k11 i10 +
         edgeTerm M0_q4 M1_q4 j00 i00 i10 j10 k00 k01 j01 +
         edgeTerm M0_q4 M1_q4 j01 i01 i11 j11 k00 k01 j00 +
         edgeTerm M0_q4 M1_q4 j10 i00 i10 j00 k10 k11 j11 +
         edgeTerm M0_q4 M1_q4 j11 i01 i11 j01 k10 k11 j10 +
         edgeTerm M0_q4 M1_q4 k00 i00 i01 k10 j00 j01 k01 +
         edgeTerm M0_q4 M1_q4 k01 i10 i11 k11 j00 j01 k00 +
         edgeTerm M0_q4 M1_q4 k10 i00 i01 k00 j10 j11 k11 +
         edgeTerm M0_q4 M1_q4 k11 i10 i11 k01 j10 j11 k10)) := by
    unfold scoreQ3Exact
    have hb := q3Mask_bits H v i j k; dsimp only at hb
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
    have hdec : ∀ (P : Prop) [Decidable P], (if P then (1 : ℕ) else 0) = if (decide P) = true then 1 else 0 := by
      intro P _; by_cases h : P <;> simp [h]
    have hact_v : act false false false = v ∧
        act true false false = Function.update v i (!v i) ∧
        act false true false = Function.update v j (!v j) ∧
        act false false true = Function.update v k (!v k) ∧
        act true true false = Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) ∧
        act true false true = Function.update (Function.update v i (!v i)) k (!Function.update v i (!v i) k) ∧
        act false true true = Function.update (Function.update v j (!v j)) k (!Function.update v j (!v j) k) ∧
        act true true true = Function.update (Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j)) k (!Function.update (Function.update v i (!v i)) j (!Function.update v i (!v i) j) k) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [act, flip, Bool.false_eq_true, ite_true, ite_false]
    dsimp only [i00, i01, i10, i11, j00, j01, j10, j11, k00, k01, k10, k11]
    simp only [hact_v.1, hact_v.2.1, hact_v.2.2.1, hact_v.2.2.2.1, hact_v.2.2.2.2.1, hact_v.2.2.2.2.2.1, hact_v.2.2.2.2.2.2.1, hact_v.2.2.2.2.2.2.2]
    simp only [hdec, etQ4_eq_edgeTerm, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, decide_eq_true_eq]
  rw [hmask_lhs]
  -- Now expand the RHS 8-vertex sum and match all 48 terms!
  simp only [Fintype.sum_bool]
  -- Simplify flip (act ...) to act ...
  have he_i00 : eTerm H M0_q4 M1_q4 (act false false false) i j k = edgeTerm M0_q4 M1_q4 i00 j00 j10 i10 k00 k10 i01 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i00, i01, i10, j00, j10, k00, k10]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, decide_eq_true_eq]
  have he_i01 : eTerm H M0_q4 M1_q4 (act false false true) i j k = edgeTerm M0_q4 M1_q4 i01 j01 j11 i11 k00 k10 i00 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i00, i01, i11, j01, j11, k00, k10]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, SimpleGraph.adj_comm H (act _ _ true) (act _ _ false), decide_eq_true_eq]
  have he_i10 : eTerm H M0_q4 M1_q4 (act false true false) i j k = edgeTerm M0_q4 M1_q4 i10 j00 j10 i00 k01 k11 i11 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i00, i10, i11, j00, j10, k01, k11]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, SimpleGraph.adj_comm H (act _ true _) (act _ false _), decide_eq_true_eq]
  have he_i11 : eTerm H M0_q4 M1_q4 (act false true true) i j k = edgeTerm M0_q4 M1_q4 i11 j01 j11 i01 k01 k11 i10 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i01, i10, i11, j01, j11, k01, k11]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, SimpleGraph.adj_comm H (act _ true _) (act _ false _), SimpleGraph.adj_comm H (act _ _ true) (act _ _ false), decide_eq_true_eq]
  have he_j00 : eTerm H M0_q4 M1_q4 (act false false false) j i k = edgeTerm M0_q4 M1_q4 j00 i00 i10 j10 k00 k01 j01 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i00, i10, j00, j01, j10, k00, k01]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, decide_eq_true_eq]
  have he_j01 : eTerm H M0_q4 M1_q4 (act false false true) j i k = edgeTerm M0_q4 M1_q4 j01 i01 i11 j11 k00 k01 j00 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i01, i11, j00, j01, j11, k00, k01]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, SimpleGraph.adj_comm H (act _ _ true) (act _ _ false), decide_eq_true_eq]
  have he_j10 : eTerm H M0_q4 M1_q4 (act true false false) j i k = edgeTerm M0_q4 M1_q4 j10 i00 i10 j00 k10 k11 j11 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i00, i10, j00, j10, j11, k10, k11]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, SimpleGraph.adj_comm H (act true _ _) (act false _ _), decide_eq_true_eq]
  have he_j11 : eTerm H M0_q4 M1_q4 (act true false true) j i k = edgeTerm M0_q4 M1_q4 j11 i01 i11 j01 k10 k11 j10 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i01, i11, j01, j10, j11, k10, k11]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, SimpleGraph.adj_comm H (act true _ _) (act false _ _), SimpleGraph.adj_comm H (act _ _ true) (act _ _ false), decide_eq_true_eq]
  have he_k00 : eTerm H M0_q4 M1_q4 (act false false false) k i j = edgeTerm M0_q4 M1_q4 k00 i00 i01 k10 j00 j01 k01 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i00, i01, j00, j01, k00, k01, k10]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, decide_eq_true_eq]
  have he_k01 : eTerm H M0_q4 M1_q4 (act false true false) k i j = edgeTerm M0_q4 M1_q4 k01 i10 i11 k11 j00 j01 k00 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i10, i11, j00, j01, k00, k01, k11]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, SimpleGraph.adj_comm H (act _ true _) (act _ false _), decide_eq_true_eq]
  have he_k10 : eTerm H M0_q4 M1_q4 (act true false false) k i j = edgeTerm M0_q4 M1_q4 k10 i00 i01 k00 j10 j11 k11 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i00, i01, j10, j11, k00, k10, k11]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, SimpleGraph.adj_comm H (act true _ _) (act false _ _), decide_eq_true_eq]
  have he_k11 : eTerm H M0_q4 M1_q4 (act true true false) k i j = edgeTerm M0_q4 M1_q4 k11 i10 i11 k01 j10 j11 k10 := by
    unfold eTerm q2Flag edgeTerm; dsimp only [i10, i11, j10, j11, k01, k10, k11]
    simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true, SimpleGraph.adj_comm H (act true _ _) (act false _ _), SimpleGraph.adj_comm H (act _ true _) (act _ false _), decide_eq_true_eq]
  -- Reduce the flipped eTerms via hef and hec:
  have hfi_e : ∀ b c, eTerm H M0_q4 M1_q4 (act true b c) i j k = eTerm H M0_q4 M1_q4 (act false b c) i j k := by
    intro b c; have h := hfi false b c; simp only [Bool.not_false] at h; rw [← h]; exact hef (act false b c) i j k hij hik
  have hfj_e : ∀ a c, eTerm H M0_q4 M1_q4 (act a true c) j i k = eTerm H M0_q4 M1_q4 (act a false c) j i k := by
    intro a c; have h := hfj a false c; simp only [Bool.not_false] at h; rw [← h]; exact hef (act a false c) j i k hij.symm hjk
  have hfk_e : ∀ a b, eTerm H M0_q4 M1_q4 (act a b true) k i j = eTerm H M0_q4 M1_q4 (act a b false) k i j := by
    intro a b; have h := hfk a b false; simp only [Bool.not_false] at h; rw [← h]; exact hef (act a b false) k i j hik.symm hjk.symm
  simp only [hec _ i j k, hec _ j i k, hec _ k i j, hfi_e, hfj_e, hfk_e,
    he_i00, he_i01, he_i10, he_i11, he_j00, he_j01, he_j10, he_j11, he_k00, he_k01, he_k10, he_k11]
  dsimp only [flip, i00, i01, i10, i11, j00, j01, j10, j11, k00, k01, k10, k11]
  simp only [hfi, hfj, hfk, Bool.not_false, Bool.not_true,
    SimpleGraph.adj_comm H (act true _ _) (act false _ _),
    SimpleGraph.adj_comm H (act _ true _) (act _ false _),
    SimpleGraph.adj_comm H (act _ _ true) (act _ _ false), decide_eq_true_eq]
  ring

private lemma sum_T3_scoreQ3Exact_ge {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n) :
    let T3 : Finset (Fin n × Fin n × Fin n) :=
      (univ ×ˢ (univ ×ˢ univ)).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
    48 * 225000000 * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ))) -
      48 * 385364208 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n) ≤
    ∑ t ∈ T3, ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2) := by
  dsimp only
  set T3 : Finset (Fin n × Fin n × Fin n) :=
    (univ ×ˢ (univ ×ˢ univ)).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  let flip (u : Fin n → Bool) (r : Fin n) := Function.update u r (!u r)
  let g (u : Fin n → Bool) (r s t : Fin n) : ℤ :=
    225000000 * (if H.Adj u (flip u r) then (1 : ℤ) else 0) + eTerm H M0_q4 M1_q4 u r s t
  have hact_sum : ∀ (i j k : Fin n) (a b c : Bool) (f : (Fin n → Bool) → ℤ),
      (∑ v : Fin n → Bool, f (let v1 := if a then flip v i else v
        let v2 := if b then flip v1 j else v1
        if c then flip v2 k else v2)) = ∑ v : Fin n → Bool, f v := by
    intro i j k a b c f
    have h1 : ∀ h : (Fin n → Bool) → ℤ, (∑ v, h (if c then flip v k else v)) = ∑ v, h v := fun h => by
      cases c
      · simp only [Bool.false_eq_true, ite_false]
      · simp only [ite_true]; exact sum_flip k h
    have h2 : ∀ h : (Fin n → Bool) → ℤ, (∑ v, h (if b then flip v j else v)) = ∑ v, h v := fun h => by
      cases b
      · simp only [Bool.false_eq_true, ite_false]
      · simp only [ite_true]; exact sum_flip j h
    have h3 : ∀ h : (Fin n → Bool) → ℤ, (∑ v, h (if a then flip v i else v)) = ∑ v, h v := fun h => by
      cases a
      · simp only [Bool.false_eq_true, ite_false]
      · simp only [ite_true]; exact sum_flip i h
    rw [h3 (fun v1 => (fun v2 => f (if c then flip v2 k else v2)) (if b then flip v1 j else v1)),
        h2 (fun v2 => f (if c then flip v2 k else v2)), h1 f]
  have hsum_t : ∀ t ∈ T3,
      (∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2)) =
      8 * ∑ v : Fin n → Bool,
        (g v t.1 t.2.1 t.2.2 + g v t.1 t.2.2 t.2.1 + g v t.2.1 t.1 t.2.2 +
         g v t.2.1 t.2.2 t.1 + g v t.2.2 t.1 t.2.1 + g v t.2.2 t.2.1 t.1) := by
    intro t ht
    have ⟨hij, hjk, hik⟩ := (mem_filter.mp ht).2
    have h1 : ∀ v, scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2) =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          (g (let v1 := if a then flip v t.1 else v
              let v2 := if b then flip v1 t.2.1 else v1
              if c then flip v2 t.2.2 else v2) t.1 t.2.1 t.2.2 +
           g (let v1 := if a then flip v t.1 else v
              let v2 := if b then flip v1 t.2.1 else v1
              if c then flip v2 t.2.2 else v2) t.1 t.2.2 t.2.1 +
           g (let v1 := if a then flip v t.1 else v
              let v2 := if b then flip v1 t.2.1 else v1
              if c then flip v2 t.2.2 else v2) t.2.1 t.1 t.2.2 +
           g (let v1 := if a then flip v t.1 else v
              let v2 := if b then flip v1 t.2.1 else v1
              if c then flip v2 t.2.2 else v2) t.2.1 t.2.2 t.1 +
           g (let v1 := if a then flip v t.1 else v
              let v2 := if b then flip v1 t.2.1 else v1
              if c then flip v2 t.2.2 else v2) t.2.2 t.1 t.2.1 +
           g (let v1 := if a then flip v t.1 else v
              let v2 := if b then flip v1 t.2.1 else v1
              if c then flip v2 t.2.2 else v2) t.2.2 t.2.1 t.1) :=
      fun v => scoreQ3Exact_eq_q3 H v hij hjk hik
    simp_rw [h1]
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
    simp only [Bool.false_eq_true, ite_true, ite_false]
    have hfl1 : ∀ (r a b c : Fin n), (∑ v, g (flip v r) a b c) = ∑ v, g v a b c :=
      fun r a b c => sum_flip r (fun v => g v a b c)
    have hfl2 : ∀ (r s a b c : Fin n), (∑ v, g (flip (flip v r) s) a b c) = ∑ v, g v a b c :=
      fun r s a b c => by rw [sum_flip r (fun v => g (flip v s) a b c), hfl1]
    have hfl3 : ∀ (r s u a b c : Fin n), (∑ v, g (flip (flip (flip v r) s) u) a b c) = ∑ v, g v a b c :=
      fun r s u a b c => by rw [sum_flip r (fun v => g (flip (flip v s) u) a b c), hfl2]
    simp only [hfl3, hfl2, hfl1]
    ring
  rw [Finset.sum_congr rfl hsum_t, ← Finset.mul_sum]
  have hperm_eq : ∀ (σ σinv : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n),
      (∀ t ∈ T3, σ t ∈ T3) → (∀ t ∈ T3, σinv t ∈ T3) →
      (∀ t ∈ T3, σinv (σ t) = t) → (∀ t ∈ T3, σ (σinv t) = t) →
      (∑ t ∈ T3, ∑ v : Fin n → Bool, g v (σ t).1 (σ t).2.1 (σ t).2.2) =
      ∑ t ∈ T3, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2 := fun σ σinv h1 h2 h3 h4 =>
    Finset.sum_bij (fun t _ => σ t) h1
      (fun a ha b hb hab => by have := congrArg σinv hab; rwa [h3 a ha, h3 b hb] at this)
      (fun b hb => ⟨σinv b, h2 b hb, h4 b hb⟩) (fun _ _ => rfl)
  have hp1 := hperm_eq (fun t => (t.1, t.2.2, t.2.1)) (fun t => (t.1, t.2.2, t.2.1))
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hp2 := hperm_eq (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2))
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hp3 := hperm_eq (fun t => (t.2.1, t.2.2, t.1)) (fun t => (t.2.2, t.1, t.2.1))
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hp4 := hperm_eq (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1))
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hp5 := hperm_eq (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun t ht => by simp only [T3, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; tauto)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have h6 : ∑ t ∈ T3, ∑ v : Fin n → Bool,
      (g v t.1 t.2.1 t.2.2 + g v t.1 t.2.2 t.2.1 + g v t.2.1 t.1 t.2.2 +
       g v t.2.1 t.2.2 t.1 + g v t.2.2 t.1 t.2.1 + g v t.2.2 t.2.1 t.1) =
      6 * ∑ t ∈ T3, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2 := by
    simp only [Finset.sum_add_distrib, hp1, hp2, hp3, hp4, hp5]; ring
  rw [h6]
  have hsum_e : (∑ t ∈ T3, ∑ v : Fin n → Bool, if H.Adj v (flip v t.1) then (1 : ℤ) else 0) =
      ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ)) := by
    have hnat : (∑ t ∈ T3, ∑ v : Fin n → Bool, if H.Adj v (flip v t.1) then (1 : ℕ) else 0) =
        (n - 1) * (n - 2) * (2 * H.edgeSet.ncard) := by
      rw [← sum_degree_eq_twice_ncard H, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcard_p : ∀ i : Fin n, (((univ.erase i) ×ˢ (univ.erase i)).filter
          fun p : Fin n × Fin n => p.1 ≠ p.2).card = (n - 1) * (n - 2) := by
        intro i
        have hs : (univ.erase i).card = n - 1 := by
          rw [Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        have hbi : (((univ.erase i) ×ˢ (univ.erase i)).filter fun p : Fin n × Fin n => p.1 ≠ p.2) =
            (univ.erase i).biUnion (fun j => ((univ.erase i).erase j).image (fun k => (j, k))) := by
          ext ⟨j, k⟩
          simp only [mem_filter, mem_product, mem_erase, mem_univ, and_true, mem_biUnion, mem_image, Prod.mk.injEq]
          constructor
          · intro ⟨⟨hj, hk⟩, hjk⟩; exact ⟨j, hj, k, ⟨hjk.symm, hk⟩, rfl, rfl⟩
          · rintro ⟨j', hj', k', ⟨hk'j', hk'i⟩, rfl, rfl⟩; exact ⟨⟨hj', hk'i⟩, hk'j'.symm⟩
        rw [hbi, Finset.card_biUnion]
        · have hstep : ∀ j ∈ univ.erase i, (((univ.erase i).erase j).image (fun k => (j, k))).card = n - 2 := by
            intro j hj
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                Finset.card_erase_of_mem hj, hs]
            omega
          rw [Finset.sum_congr rfl hstep, Finset.sum_const, hs, smul_eq_mul]
        · intro j1 _ j2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro x hx1 hx2; rcases mem_image.mp hx1 with ⟨k1, _, rfl⟩; rcases mem_image.mp hx2 with ⟨k2, _, h2⟩
          exact hne (Prod.mk.inj h2).1.symm
      have hT_eq : T3 = univ.biUnion (fun i : Fin n =>
          (((univ.erase i) ×ˢ (univ.erase i)).filter fun p : Fin n × Fin n => p.1 ≠ p.2).image
            fun p => (i, p.1, p.2)) := by
        ext ⟨i, j, k⟩
        simp only [T3, mem_filter, mem_product, mem_univ, true_and, and_true, mem_biUnion, mem_image,
          mem_erase, Prod.mk.injEq]
        constructor
        · intro ⟨hij, hjk, hik⟩; exact ⟨i, (j, k), ⟨⟨hij.symm, hik.symm⟩, hjk⟩, rfl, rfl, rfl⟩
        · rintro ⟨i', ⟨j', k'⟩, ⟨⟨hj'i', hk'i'⟩, hj'k'⟩, rfl, rfl, rfl⟩; exact ⟨hj'i'.symm, hj'k', hk'i'.symm⟩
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
      · intro i1 _ i2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨p1, _, rfl⟩; rcases mem_image.mp hx2 with ⟨p2, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    have hcast : ((∑ t ∈ T3, ∑ v : Fin n → Bool, if H.Adj v (flip v t.1) then (1 : ℕ) else 0 : ℕ) : ℤ) =
        ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ)) := by
      rw [hnat]; push_cast; ring
    simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using hcast
  have hlo := q3_sos_lower_bound H M0_q4 M1_q4 V0_q4 V1_q4 385364208
    (fun a b ha hb => M0_q4_eq ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a b ha hb => M1_q4_eq ⟨a, ha⟩ ⟨b, hb⟩)
    (fun a ha => M_q4_diag ⟨a, ha⟩)
  have hexp : (∑ t ∈ T3, ∑ v : Fin n → Bool, g v t.1 t.2.1 t.2.2) =
      225000000 * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ))) +
      ∑ t ∈ T3, ∑ v : Fin n → Bool, eTerm H M0_q4 M1_q4 v t.1 t.2.1 t.2.2 := by
    dsimp only [g]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_e]
  linarith

private lemma sum_T4_q2_single_ge {n : ℕ} (H : SimpleGraph (Fin n → Bool)) :
    let T4 : Finset (Fin n × Fin n × Fin n × Fin n) :=
      (univ ×ˢ (univ ×ˢ (univ ×ˢ univ))).filter fun t =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2;
    -(10016848 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n)) ≤
    ∑ t ∈ T4, ∑ v : Fin n → Bool,
      wDot (getW (q3Mask H v t.1 t.2.1 t.2.2.1)) (getW (q3Mask H v t.1 t.2.1 t.2.2.2)) := by
  dsimp only
  set T4 : Finset (Fin n × Fin n × Fin n × Fin n) :=
    (univ ×ˢ (univ ×ˢ (univ ×ˢ univ))).filter fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2
  have hpoint : ∀ (v : Fin n → Bool) (i : Fin n) (j : Fin n), i ≠ j →
      -(10016848 * ((n - 2 : ℕ) : ℤ)) ≤
      ∑ k ∈ (univ.erase i).erase j, ∑ l ∈ ((univ.erase i).erase j).erase k,
        wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j l)) := by
    intro v i j hij
    let s : Finset (Fin n) := (univ.erase i).erase j
    have hscard : s.card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      omega
    -- Common Q_2 face weight wt0 for all k ∈ s:
    by_cases hne : s.Nonempty
    · obtain ⟨k0, hk0⟩ := hne
      let f0 : ℕ := faceC0 (q3Mask H v i j k0)
      have hf_eq : ∀ k ∈ s, faceC0 (q3Mask H v i j k) = f0 :=
        fun k _ => faceC0_q3Mask_eq H v i j k k0
      have hwt_nonneg : 0 ≤ wtQ2 f0 := by
        have h : ∀ f : ℕ, 0 ≤ wtQ2 f := fun f => by unfold wtQ2; split <;> omega
        exact h f0
      have hwdot_eq : ∀ k ∈ s, ∀ l ∈ s,
          wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j l)) =
          wtQ2 f0 * (
            (getW (q3Mask H v i j k)).x0 * (getW (q3Mask H v i j l)).x0 +
            (getW (q3Mask H v i j k)).x1 * (getW (q3Mask H v i j l)).x1 +
            (getW (q3Mask H v i j k)).x2 * (getW (q3Mask H v i j l)).x2 +
            (getW (q3Mask H v i j k)).x3 * (getW (q3Mask H v i j l)).x3 +
            (getW (q3Mask H v i j k)).x4 * (getW (q3Mask H v i j l)).x4 +
            (getW (q3Mask H v i j k)).x5 * (getW (q3Mask H v i j l)).x5 +
            (getW (q3Mask H v i j k)).x6 * (getW (q3Mask H v i j l)).x6 +
            (getW (q3Mask H v i j k)).x7 * (getW (q3Mask H v i j l)).x7 +
            (getW (q3Mask H v i j k)).x8 * (getW (q3Mask H v i j l)).x8 +
            (getW (q3Mask H v i j k)).x9 * (getW (q3Mask H v i j l)).x9) := by
        intro k hk l _
        by_cases ht : isTight (q3Mask H v i j k) = true
        · unfold wDot; rw [(getW_props _ (q3Mask_lt ..)).2.1 ht, hf_eq k hk]
        · have hf := Bool.eq_false_iff.mpr ht
          rw [(getW_props _ (q3Mask_lt ..)).1 hf]; unfold wDot wZero; ring
      have hsq_sum : ∀ (g : Fin n → ℤ), 0 ≤ ∑ k ∈ s, ∑ l ∈ s, g k * g l := by
        intro g
        have h : (∑ k ∈ s, ∑ l ∈ s, g k * g l) = (∑ k ∈ s, g k) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
        rw [h]; exact sq_nonneg _
      have hpsd : 0 ≤ ∑ k ∈ s, ∑ l ∈ s, wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j l)) := by
        have h1 : (∑ k ∈ s, ∑ l ∈ s, wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j l))) =
            wtQ2 f0 * (
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x0 * (getW (q3Mask H v i j l)).x0) +
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x1 * (getW (q3Mask H v i j l)).x1) +
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x2 * (getW (q3Mask H v i j l)).x2) +
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x3 * (getW (q3Mask H v i j l)).x3) +
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x4 * (getW (q3Mask H v i j l)).x4) +
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x5 * (getW (q3Mask H v i j l)).x5) +
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x6 * (getW (q3Mask H v i j l)).x6) +
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x7 * (getW (q3Mask H v i j l)).x7) +
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x8 * (getW (q3Mask H v i j l)).x8) +
              (∑ k ∈ s, ∑ l ∈ s, (getW (q3Mask H v i j k)).x9 * (getW (q3Mask H v i j l)).x9)) := by
          rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => hwdot_eq k hk l hl]
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [h1]
        exact mul_nonneg hwt_nonneg (by
          linarith [hsq_sum (fun k => (getW (q3Mask H v i j k)).x0),
            hsq_sum (fun k => (getW (q3Mask H v i j k)).x1),
            hsq_sum (fun k => (getW (q3Mask H v i j k)).x2),
            hsq_sum (fun k => (getW (q3Mask H v i j k)).x3),
            hsq_sum (fun k => (getW (q3Mask H v i j k)).x4),
            hsq_sum (fun k => (getW (q3Mask H v i j k)).x5),
            hsq_sum (fun k => (getW (q3Mask H v i j k)).x6),
            hsq_sum (fun k => (getW (q3Mask H v i j k)).x7),
            hsq_sum (fun k => (getW (q3Mask H v i j k)).x8),
            hsq_sum (fun k => (getW (q3Mask H v i j k)).x9)])
      have hsplit : (∑ k ∈ s, ∑ l ∈ s, wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j l))) =
          (∑ k ∈ s, wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j k))) +
          (∑ k ∈ s, ∑ l ∈ s.erase k, wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        exact (Finset.add_sum_erase s (fun l => wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j l))) hk).symm
      have hdiag : ∑ k ∈ s, wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j k)) ≤
          10016848 * ((n - 2 : ℕ) : ℤ) := by
        calc ∑ k ∈ s, wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j k))
            ≤ ∑ _k ∈ s, (10016848 : ℤ) := Finset.sum_le_sum fun k _ => (getW_props _ (q3Mask_lt ..)).2.2.2
          _ = 10016848 * ((n - 2 : ℕ) : ℤ) := by rw [Finset.sum_const, hscard, nsmul_eq_mul, mul_comm]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero : n - 2 = 0 := by rw [← hscard, hne, Finset.card_empty]
      simp [s, hne, hzero]
  have hsum_all : -(10016848 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n)) ≤
      ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j ∈ univ.erase i,
        ∑ k ∈ (univ.erase i).erase j, ∑ l ∈ ((univ.erase i).erase j).erase k,
          wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j l)) := by
    have hcard_e : ∀ i : Fin n, (univ.erase i).card = n - 1 := fun i => by
      rw [Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    calc -(10016848 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n))
        = ∑ _v : Fin n → Bool, ∑ i : Fin n, ∑ _j ∈ univ.erase i, -(10016848 * ((n - 2 : ℕ) : ℤ)) := by
          simp [hcard_e, Fintype.card_pi, Fintype.card_bool]; ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j hj => hpoint v i j (Finset.ne_of_mem_erase hj).symm
  have hrew : (∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j ∈ univ.erase i,
        ∑ k ∈ (univ.erase i).erase j, ∑ l ∈ ((univ.erase i).erase j).erase k,
          wDot (getW (q3Mask H v i j k)) (getW (q3Mask H v i j l))) =
      ∑ t ∈ T4, ∑ v : Fin n → Bool,
        wDot (getW (q3Mask H v t.1 t.2.1 t.2.2.1)) (getW (q3Mask H v t.1 t.2.1 t.2.2.2)) := by
    rw [Finset.sum_comm (s := T4)]
    refine Finset.sum_congr rfl fun v _ => ?_
    symm
    have hT4 : T4 = univ.biUnion (fun i : Fin n => (univ.erase i).biUnion (fun j : Fin n =>
        ((univ.erase i).erase j).biUnion (fun k : Fin n =>
          (((univ.erase i).erase j).erase k).image (fun l => (i, j, k, l))))) := by
      ext ⟨i, j, k, l⟩
      simp only [T4, mem_filter, mem_product, mem_univ, true_and, and_true, mem_biUnion, mem_erase,
        mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨hij, hik, hil, hjk, hjl, hkl⟩
        exact ⟨i, j, hij.symm, k, ⟨hjk.symm, hik.symm⟩, l, ⟨hkl.symm, hjl.symm, hil.symm⟩, rfl, rfl, rfl, rfl⟩
      · rintro ⟨i', j', hj'i', k', ⟨hk'j', hk'i'⟩, l', ⟨hl'k', hl'j', hl'i'⟩, rfl, rfl, rfl, rfl⟩
        exact ⟨hj'i'.symm, hk'i'.symm, hl'i'.symm, hk'j'.symm, hl'j'.symm, hl'k'.symm⟩
    rw [hT4, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_image]
          intro a _ b _ hab; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hab).2).2).2
        · intro k1 _ k2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro x hx1 hx2; rcases mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases mem_image.mp hx2 with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h2).2).2).1.symm
      · intro j1 _ j2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx1 hx2; rcases mem_biUnion.mp hx1 with ⟨_, _, h1⟩; rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_biUnion.mp hx2 with ⟨_, _, h2⟩; rcases mem_image.mp h2 with ⟨_, _, h2'⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h2').2).1.symm
    · intro i1 _ i2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_biUnion.mp hx1 with ⟨_, _, h1⟩; rcases mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases mem_biUnion.mp hx2 with ⟨_, _, h2⟩; rcases mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases mem_image.mp h2' with ⟨_, _, h2''⟩
      exact hne (Prod.mk.inj h2'').1.symm
  linarith

lemma c4_of_density_ge_605999 {n : ℕ} (hn : 2000000 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (he : (605999 / 1000000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H := by
  by_contra hfree
  set T4 : Finset (Fin n × Fin n × Fin n × Fin n) :=
    (univ ×ˢ (univ ×ˢ (univ ×ˢ univ))).filter fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2
  set T3 : Finset (Fin n × Fin n × Fin n) :=
    (univ ×ˢ (univ ×ˢ univ)).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  have hT4_card : T4.card = n * (n - 1) * (n - 2) * (n - 3) := by
    have hT4_bi : T4 = T3.biUnion (fun t => (((univ.erase t.1).erase t.2.1).erase t.2.2).image
        (fun l => (t.1, t.2.1, t.2.2, l))) := by
      ext ⟨i, j, k, l⟩
      simp only [T4, T3, mem_filter, mem_product, mem_univ, true_and, and_true, mem_biUnion,
        mem_erase, mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨hij, hik, hil, hjk, hjl, hkl⟩
        exact ⟨(i, j, k), ⟨hij, hjk, hik⟩, l, ⟨hkl.symm, hjl.symm, hil.symm⟩, rfl, rfl, rfl, rfl⟩
      · rintro ⟨⟨i', j', k'⟩, ⟨hij, hjk, hik⟩, l', ⟨hlk, hlj, hli⟩, rfl, rfl, rfl, rfl⟩
        exact ⟨hij, hik, hli.symm, hjk, hlj.symm, hlk.symm⟩
    have hT3_card : T3.card = n * (n - 1) * (n - 2) := by
      have hbi : T3 = univ.biUnion (fun i : Fin n => (univ.erase i).biUnion (fun j : Fin n =>
          ((univ.erase i).erase j).image (fun k => (i, j, k)))) := by
        ext ⟨i, j, k⟩
        simp only [T3, mem_filter, mem_product, mem_univ, true_and, and_true, mem_biUnion,
          mem_erase, mem_image, Prod.mk.injEq]
        constructor
        · intro ⟨hij, hjk, hik⟩; exact ⟨i, j, hij.symm, k, ⟨hjk.symm, hik.symm⟩, rfl, rfl, rfl⟩
        · rintro ⟨i', j', hji, k', ⟨hkj, hki⟩, rfl, rfl, rfl⟩; exact ⟨hji.symm, hkj.symm, hki.symm⟩
      rw [hbi, Finset.card_biUnion]
      · have hstep : ∀ i : Fin n, ((univ.erase i).biUnion (fun j : Fin n =>
            ((univ.erase i).erase j).image (fun k => (i, j, k)))).card = (n - 1) * (n - 2) := by
          intro i
          rw [Finset.card_biUnion]
          · have h2 : ∀ j ∈ univ.erase i, (((univ.erase i).erase j).image (fun k => (i, j, k))).card = n - 2 := by
              intro j hj
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
                  Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
              omega
            rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
                card_univ, Fintype.card_fin, smul_eq_mul]
          · intro j1 _ j2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro x hx1 hx2; rcases mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases mem_image.mp hx2 with ⟨_, _, h2⟩
            exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
        rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_const, card_univ, Fintype.card_fin,
            smul_eq_mul, mul_assoc]
      · intro i1 _ i2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx1 hx2; rcases mem_biUnion.mp hx1 with ⟨_, _, h1⟩; rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_biUnion.mp hx2 with ⟨_, _, h2⟩; rcases mem_image.mp h2 with ⟨_, _, h2'⟩
        exact hne (Prod.mk.inj h2').1.symm
    rw [hT4_bi, Finset.card_biUnion]
    · have hstep : ∀ t ∈ T3, ((((univ.erase t.1).erase t.2.1).erase t.2.2).image
          (fun l => (t.1, t.2.1, t.2.2, l))).card = n - 3 := by
        intro t ht
        have ⟨hij, hjk, hik⟩ := (mem_filter.mp ht).2
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, mem_univ _⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
            Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      rw [Finset.sum_congr rfl hstep, Finset.sum_const, hT3_card, smul_eq_mul]
    · intro t1 _ t2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2; rcases mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases mem_image.mp hx2 with ⟨_, _, h2⟩
      have heq := Prod.mk.inj h2
      have heq2 := Prod.mk.inj heq.2
      have heq3 := Prod.mk.inj heq2.2
      exact hne (Prod.ext heq.1.symm (Prod.ext heq2.1.symm heq3.1.symm))
  -- Upper bound from scoreQ4_le_global:
  have hup : ∑ t ∈ T4, ∑ v : Fin n → Bool, scoreQ4 H v t.1 t.2.1 t.2.2.1 t.2.2.2 ≤
      52358192092 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * (2 : ℤ) ^ n) := by
    calc ∑ t ∈ T4, ∑ v : Fin n → Bool, scoreQ4 H v t.1 t.2.1 t.2.2.1 t.2.2.2
        ≤ ∑ _t ∈ T4, ∑ _v : Fin n → Bool, (52358192092 : ℤ) :=
          Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun v _ => by
            have ⟨h1, h2, h3, h4, h5, h6⟩ := (mem_filter.mp ht).2
            exact scoreQ4_le_global H hfree v h1 h2 h3 h4 h5 h6
      _ = 52358192092 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * (2 : ℤ) ^ n) := by
          simp [hT4_card, Fintype.card_pi, Fintype.card_bool]; ring
  -- Helper: T4-sum of any function of 3 coordinates equals (n - 3) * T3-sum:
  have hT4_to_T3 : ∀ (f : Fin n → Fin n → Fin n → ℤ),
      (∑ t ∈ T4, f t.1 t.2.1 t.2.2.1) = ((n - 3 : ℕ) : ℤ) * ∑ t ∈ T3, f t.1 t.2.1 t.2.2 := by
    intro f
    have hT4_bi : T4 = T3.biUnion (fun t => (((univ.erase t.1).erase t.2.1).erase t.2.2).image
        (fun l => (t.1, t.2.1, t.2.2, l))) := by
      ext ⟨i, j, k, l⟩
      simp only [T4, T3, mem_filter, mem_product, mem_univ, true_and, and_true, mem_biUnion,
        mem_erase, mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨hij, hik, hil, hjk, hjl, hkl⟩
        exact ⟨(i, j, k), ⟨hij, hjk, hik⟩, l, ⟨hkl.symm, hjl.symm, hil.symm⟩, rfl, rfl, rfl, rfl⟩
      · rintro ⟨⟨i', j', k'⟩, ⟨hij, hjk, hik⟩, l', ⟨hlk, hlj, hli⟩, rfl, rfl, rfl, rfl⟩
        exact ⟨hij, hik, hli.symm, hjk, hlj.symm, hlk.symm⟩
    rw [hT4_bi, Finset.sum_biUnion, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ⟨hij, hjk, hik⟩ := (mem_filter.mp ht).2
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]
      dsimp only
      rw [Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, mem_univ _⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : n - 1 - 1 - 1 = n - 3 := by omega
      rw [this]
    · intro t1 _ t2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2; rcases mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases mem_image.mp hx2 with ⟨_, _, h2⟩
      have heq := Prod.mk.inj h2; have heq2 := Prod.mk.inj heq.2; have heq3 := Prod.mk.inj heq2.2
      exact hne (Prod.ext heq.1.symm (Prod.ext heq2.1.symm heq3.1.symm))
  -- Helper: T4 permutation invariance:
  have hT4_perm : ∀ (σ σinv : Fin n × Fin n × Fin n × Fin n → Fin n × Fin n × Fin n × Fin n)
      (f : Fin n × Fin n × Fin n × Fin n → ℤ),
      (∀ t ∈ T4, σ t ∈ T4) → (∀ t ∈ T4, σinv t ∈ T4) →
      (∀ t ∈ T4, σinv (σ t) = t) → (∀ t ∈ T4, σ (σinv t) = t) →
      (∑ t ∈ T4, f (σ t)) = ∑ t ∈ T4, f t := fun σ σinv f h1 h2 h3 h4 =>
    Finset.sum_bij (fun t _ => σ t) h1
      (fun a ha b hb hab => by have := congrArg σinv hab; rwa [h3 a ha, h3 b hb] at this)
      (fun b hb => ⟨σinv b, h2 b hb, h4 b hb⟩) (fun _ _ => rfl)
  -- Sum of the 8 Q_3 faces over T4:
  let Sq3 : ℤ := ∑ t ∈ T3, ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2)
  have h8_q3 : (∑ t ∈ T4, ∑ v : Fin n → Bool,
      (scoreQ3Exact (q3Mask H v t.2.1 t.2.2.1 t.2.2.2) +
       scoreQ3Exact (q3Mask H (Function.update v t.1 (!v t.1)) t.2.1 t.2.2.1 t.2.2.2) +
       scoreQ3Exact (q3Mask H v t.1 t.2.2.1 t.2.2.2) +
       scoreQ3Exact (q3Mask H (Function.update v t.2.1 (!v t.2.1)) t.1 t.2.2.1 t.2.2.2) +
       scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2.2) +
       scoreQ3Exact (q3Mask H (Function.update v t.2.2.1 (!v t.2.2.1)) t.1 t.2.1 t.2.2.2) +
       scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2.1) +
       scoreQ3Exact (q3Mask H (Function.update v t.2.2.2 (!v t.2.2.2)) t.1 t.2.1 t.2.2.1))) =
      8 * ((n - 3 : ℕ) : ℤ) * Sq3 := by
    simp only [Finset.sum_add_distrib]
    have hfl : ∀ (r a b c : Fin n),
        (∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H (Function.update v r (!v r)) a b c)) =
        ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v a b c) :=
      fun r a b c => sum_flip r (fun v => scoreQ3Exact (q3Mask H v a b c))
    simp only [hfl]
    have ha : (∑ t ∈ T4, ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.2.1 t.2.2.1 t.2.2.2)) =
        ((n - 3 : ℕ) : ℤ) * Sq3 := by
      have h1 := hT4_perm (fun t => (t.2.1, t.2.2.1, t.2.2.2, t.1)) (fun t => (t.2.2.2, t.1, t.2.1, t.2.2.1))
        (fun t => ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2.1))
        (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
        (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)
      exact h1.trans (hT4_to_T3 (fun i j k => ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v i j k)))
    have hb : (∑ t ∈ T4, ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.1 t.2.2.1 t.2.2.2)) =
        ((n - 3 : ℕ) : ℤ) * Sq3 := by
      have h1 := hT4_perm (fun t => (t.1, t.2.2.1, t.2.2.2, t.2.1)) (fun t => (t.1, t.2.2.2, t.2.1, t.2.2.1))
        (fun t => ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2.1))
        (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
        (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)
      exact h1.trans (hT4_to_T3 (fun i j k => ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v i j k)))
    have hc : (∑ t ∈ T4, ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2.2)) =
        ((n - 3 : ℕ) : ℤ) * Sq3 := by
      have h1 := hT4_perm (fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1)) (fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1))
        (fun t => ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2.1))
        (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
        (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)
      exact h1.trans (hT4_to_T3 (fun i j k => ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v i j k)))
    have hd : (∑ t ∈ T4, ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v t.1 t.2.1 t.2.2.1)) =
        ((n - 3 : ℕ) : ℤ) * Sq3 := hT4_to_T3 (fun i j k => ∑ v : Fin n → Bool, scoreQ3Exact (q3Mask H v i j k))
    rw [ha, hb, hc, hd]; ring
  -- Sum of the 24 Q_2 terms over T4:
  let Sq2 : ℤ := ∑ t ∈ T4, ∑ v : Fin n → Bool,
    wDot (getW (q3Mask H v t.1 t.2.1 t.2.2.1)) (getW (q3Mask H v t.1 t.2.1 t.2.2.2))
  have h24_q2 : (∑ t ∈ T4, ∑ v : Fin n → Bool, q2SosQ4 H v t.1 t.2.1 t.2.2.1 t.2.2.2) = 24 * Sq2 := by
    unfold q2SosQ4; dsimp only
    simp only [Finset.sum_add_distrib]
    have hfl1 : ∀ (r p q a b : Fin n),
        (∑ v : Fin n → Bool, wDot (getW (q3Mask H (Function.update v r (!v r)) p q a)) (getW (q3Mask H (Function.update v r (!v r)) p q b))) =
        ∑ v : Fin n → Bool, wDot (getW (q3Mask H v p q a)) (getW (q3Mask H v p q b)) :=
      fun r p q a b => sum_flip r (fun v => wDot (getW (q3Mask H v p q a)) (getW (q3Mask H v p q b)))
    have hfl2 : ∀ (r s p q a b : Fin n),
        (∑ v : Fin n → Bool, wDot (getW (q3Mask H (Function.update (Function.update v r (!v r)) s (!Function.update v r (!v r) s)) p q a)) (getW (q3Mask H (Function.update (Function.update v r (!v r)) s (!Function.update v r (!v r) s)) p q b))) =
        ∑ v : Fin n → Bool, wDot (getW (q3Mask H v p q a)) (getW (q3Mask H v p q b)) := by
      intro r s p q a b
      rw [sum_flip r (fun v => wDot (getW (q3Mask H (Function.update v s (!v s)) p q a)) (getW (q3Mask H (Function.update v s (!v s)) p q b))), hfl1]
    simp only [hfl2, hfl1]
    have hp_02 := hT4_perm (fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)) (fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2))
      (fun t => ∑ v : Fin n → Bool, wDot (getW (q3Mask H v t.1 t.2.1 t.2.2.1)) (getW (q3Mask H v t.1 t.2.1 t.2.2.2)))
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
    have hp_03 := hT4_perm (fun t => (t.1, t.2.2.2, t.2.1, t.2.2.1)) (fun t => (t.1, t.2.2.1, t.2.2.2, t.2.1))
      (fun t => ∑ v : Fin n → Bool, wDot (getW (q3Mask H v t.1 t.2.1 t.2.2.1)) (getW (q3Mask H v t.1 t.2.1 t.2.2.2)))
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
    have hp_12 := hT4_perm (fun t => (t.2.1, t.2.2.1, t.1, t.2.2.2)) (fun t => (t.2.2.1, t.1, t.2.1, t.2.2.2))
      (fun t => ∑ v : Fin n → Bool, wDot (getW (q3Mask H v t.1 t.2.1 t.2.2.1)) (getW (q3Mask H v t.1 t.2.1 t.2.2.2)))
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
    have hp_13 := hT4_perm (fun t => (t.2.1, t.2.2.2, t.1, t.2.2.1)) (fun t => (t.2.2.1, t.1, t.2.2.2, t.2.1))
      (fun t => ∑ v : Fin n → Bool, wDot (getW (q3Mask H v t.1 t.2.1 t.2.2.1)) (getW (q3Mask H v t.1 t.2.1 t.2.2.2)))
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
    have hp_23 := hT4_perm (fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1)) (fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1))
      (fun t => ∑ v : Fin n → Bool, wDot (getW (q3Mask H v t.1 t.2.1 t.2.2.1)) (getW (q3Mask H v t.1 t.2.1 t.2.2.2)))
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun t ht => by simp only [T4, mem_filter, mem_product, mem_univ, true_and] at ht ⊢; rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩; exact ⟨by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm, by first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm | exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
    dsimp only at hp_02 hp_03 hp_12 hp_13 hp_23
    rw [hp_02, hp_03, hp_12, hp_13, hp_23]; ring
  have hsum_split : (∑ t ∈ T4, ∑ v : Fin n → Bool, scoreQ4 H v t.1 t.2.1 t.2.2.1 t.2.2.2) =
      8 * ((n - 3 : ℕ) : ℤ) * Sq3 + 24 * Sq2 := by
    unfold scoreQ4; dsimp only
    simp only [Finset.sum_add_distrib, ← h24_q2]
    rw [← h8_q3]; simp only [Finset.sum_add_distrib]; try ring
  have hlo3 := sum_T3_scoreQ3Exact_ge H hH
  have hlo2 := sum_T4_q2_single_ge H
  have hnm3_nn : (0 : ℤ) ≤ ((n - 3 : ℕ) : ℤ) := Nat.cast_nonneg _
  have hlo3_mul : 8 * ((n - 3 : ℕ) : ℤ) *
      (48 * 225000000 * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ))) -
       48 * 385364208 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n)) ≤
      8 * ((n - 3 : ℕ) : ℤ) * Sq3 :=
    mul_le_mul_of_nonneg_left hlo3 (by linarith)
  have hcomb : 86400000000 * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * (2 * (H.edgeSet.ncard : ℤ))) ≤
      52358192092 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * (2 : ℤ) ^ n) +
      147979855872 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * (2 : ℤ) ^ n) +
      240404352 * ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n) := by
    linarith
  have hcombR : (86400000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 * (H.edgeSet.ncard : ℝ))) ≤
      52358192092 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ n) +
      147979855872 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 3) * (2 : ℝ) ^ n) +
      240404352 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n) := by
    have h1 := Int.cast_le (R := ℝ).mpr hcomb
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (le_trans (by decide : 1 ≤ 2000000) hn))
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      simpa using (Nat.cast_sub (R := ℝ) (le_trans (by decide : 2 ≤ 2000000) hn))
    have hn3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      simpa using (Nat.cast_sub (R := ℝ) (le_trans (by decide : 3 ≤ 2000000) hn))
    push_cast at h1; rw [hn1, hn2, hn3] at h1; ring_nf at h1 ⊢; linarith
  have h2pow : 2 * (2 : ℝ) ^ (n - 1 : ℕ) = (2 : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2000000) hn)]
  have h2e : (605999 / 1000000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n ≤ 2 * (H.edgeSet.ncard : ℝ) := by
    have := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)
    have h1 : 2 * ((605999 / 1000000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)) =
        (605999 / 1000000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n := by
      rw [← h2pow]; ring
    linarith
  have hnR : (2000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact mul_pos (mul_pos (by linarith) (by linarith)) h2p
  have hnm23 : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) := by nlinarith
  have hlhs : (86400000000 : ℝ) * ((605999 / 1000000 : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
      ((n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n) ≤
      (86400000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 * (H.edgeSet.ncard : ℝ))) := by
    have hcoef : (0 : ℝ) ≤ 86400000000 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    have h1 := mul_le_mul_of_nonneg_left h2e hcoef
    have hL : (86400000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * ((605999 / 1000000 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n) =
        (86400000000 : ℝ) * ((605999 / 1000000 : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * ((n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n) := by ring
    have hR : (86400000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * (2 * (H.edgeSet.ncard : ℝ)) =
        (86400000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 * (H.edgeSet.ncard : ℝ))) := by ring
    linarith
  have hdiv : (86400000000 : ℝ) * ((605999 / 1000000 : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) ≤
      52358192092 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) + 147979855872 * ((n : ℝ) - 3) + 240404352 * ((n : ℝ) - 2) := by
    nlinarith only [hlhs, hcombR, hfac_pos]
  nlinarith only [hdiv, hnR]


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

/-- Low degree-variance regime (`0 < ε < 53 / 500`, `V < (ε / 2) * n^2 * 2^n`) for a single
maximal `C_4`-free subgraph of `Q_n`, equipped with both proved `Q_3` degree-star bounds and
the proved `Q_3` flag-algebra 2-star-edge ceiling. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 53 / 500 → ∀ᶠ n : ℕ in atTop,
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
  by_cases hbig : (53 / 500 : ℝ) ≤ δ
  · refine ⟨2000000, fun L R hL hR hLfree hRfree _ _ => ?_⟩
    refine ⟨0, Fin.elim0, Fin.elim0, fun ⟨_, i⟩ => i.elim0, fun j => j.elim0, ?_⟩
    have hLlt : (L.edgeSet.ncard : ℝ) < (605999 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 - 1 : ℕ) := by
      by_contra hge
      exact hLfree (c4_of_density_ge_605999 le_rfl L hL (le_of_not_gt hge))
    have hRlt : (R.edgeSet.ncard : ℝ) < (605999 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 - 1 : ℕ) := by
      by_contra hge
      exact hRfree (c4_of_density_ge_605999 le_rfl R hR (le_of_not_gt hge))
    have h2pow : 2 * (2 : ℝ) ^ (2000000 - 1 : ℕ) = (2 : ℝ) ^ (2000000 : ℕ) := by
      rw [← pow_succ']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2000000 : ℕ) := by positivity
    have hsum : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) <
        (605999 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 : ℕ) := by
      have hadd := add_lt_add hLlt hRlt
      have hrhs : (605999 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 - 1 : ℕ) +
          (605999 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 - 1 : ℕ) =
          (605999 / 1000000 : ℝ) * (2000000 : ℝ) * (2 : ℝ) ^ (2000000 : ℕ) := by
        rw [← two_mul, ← mul_assoc, mul_comm 2, mul_assoc, mul_assoc, h2pow, ← mul_assoc]
      exact lt_of_lt_of_eq hadd hrhs
    have hcoef : (605999 / 1000000 : ℝ) * (2000000 : ℝ) + 1 ≤ (1 / 2 + δ) * ((2000000 : ℝ) + 1) := by
      linarith
    have h1 : (L.edgeSet.ncard : ℝ) + (R.edgeSet.ncard : ℝ) + (2 : ℝ) ^ (2000000 : ℕ) ≤
        ((605999 / 1000000 : ℝ) * (2000000 : ℝ) + 1) * (2 : ℝ) ^ (2000000 : ℕ) := by
      rw [add_mul, one_mul]
      gcongr
    have h2 : ((605999 / 1000000 : ℝ) * (2000000 : ℝ) + 1) * (2 : ℝ) ^ (2000000 : ℕ) ≤
        (1 / 2 + δ) * ((2000000 : ℝ) + 1) * (2 : ℝ) ^ (2000000 : ℕ) :=
      mul_le_mul_of_nonneg_right hcoef h2pos.le
    push_cast
    simpa [add_zero] using le_trans h1 h2
  · push Not at hbig
    set ε : ℝ := (99 / 100 : ℝ) * δ
    have hεpos : 0 < ε := by dsimp only [ε]; linarith
    have hεlt : ε < 53 / 500 := by dsimp only [ε]; linarith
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
