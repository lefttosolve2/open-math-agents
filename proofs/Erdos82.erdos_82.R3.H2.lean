import OMAReductions.R_Erdos82_erdos_82_R3
import Mathlib

open Finset

private noncomputable def ramseyWeight (x : ℝ) (a b : ℕ) : ℝ :=
  (1 + x) ^ a * (1 + x⁻¹) ^ b

private lemma ramseyWeight_one_le {x : ℝ} (hx : 0 < x) (a b : ℕ) :
    1 ≤ ramseyWeight x a b := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_pow₀ (by linarith)
  · exact one_le_pow₀ (by have := inv_pos.mpr hx; linarith)

private lemma ramseyWeight_succ_succ {x : ℝ} (hx : 0 < x) (a b : ℕ) :
    ramseyWeight x (a + 1) (b + 1) =
      ramseyWeight x a (b + 1) + ramseyWeight x (a + 1) b := by
  have h : (1 + x) * (1 + x⁻¹) = (1 + x) + (1 + x⁻¹) := by
    have hi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    nlinarith
  calc
    _ = ramseyWeight x a b * ((1 + x) * (1 + x⁻¹)) := by
      simp only [ramseyWeight, pow_succ]
      ring
    _ = _ := by
      rw [h]
      simp only [ramseyWeight, pow_succ]
      ring

-- This is the Erdős–Szekeres recursion with asymmetric weights.
private lemma card_add_one_le_ramseyWeight {V : Type*} (G : SimpleGraph V)
    {x : ℝ} (hx : 0 < x) (a b : ℕ) (U : Finset V)
    (hc : ∀ S : Finset V, S ⊆ U → G.IsClique S → S.card ≤ a)
    (hi : ∀ S : Finset V, S ⊆ U → G.IsIndepSet S → S.card ≤ b) :
    (U.card : ℝ) + 1 ≤ ramseyWeight x a b := by
  classical
  induction a generalizing b U with
  | zero =>
    have he : U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have := hc {v} (singleton_subset_iff.mpr hv) (by simp)
      simp at this
    simpa [he] using ramseyWeight_one_le hx 0 b
  | succ a iha =>
    induction b generalizing U with
    | zero =>
      have he : U = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have := hi {v} (singleton_subset_iff.mpr hv)
          (by rw [← G.isClique_compl]; simp)
        simp at this
      simpa [he] using ramseyWeight_one_le hx (a + 1) 0
    | succ b ihb =>
      rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simpa using ramseyWeight_one_le hx (a + 1) (b + 1)
      let A := (U.erase v).filter (G.Adj v)
      let B := (U.erase v).filter (fun w => ¬ G.Adj v w)
      have hA : A ⊆ U := (filter_subset _ _).trans (erase_subset _ _)
      have hB : B ⊆ U := (filter_subset _ _).trans (erase_subset _ _)
      have ha := iha (b + 1) A (by
        intro S hS hs
        have hmem : v ∉ S := fun h => (mem_erase.mp (mem_filter.mp (hS h)).1).1 rfl
        have hinsert : G.IsClique (↑(insert v S) : Set V) := by
          rw [coe_insert]
          exact hs.insert (fun w hw _ => (mem_filter.mp (hS hw)).2)
        have h := hc (insert v S) (insert_subset hv (hS.trans hA)) hinsert
        rwa [card_insert_of_notMem hmem, Nat.add_le_add_iff_right] at h)
        (fun S hS => hi S (hS.trans hA))
      have hb := ihb B (fun S hS => hc S (hS.trans hB)) (by
        intro S hS hs
        have hmem : v ∉ S := fun h => (mem_erase.mp (mem_filter.mp (hS h)).1).1 rfl
        have hcompl : Gᶜ.IsClique (S : Set V) := G.isClique_compl.mpr hs
        have hinsert : Gᶜ.IsClique (↑(insert v S) : Set V) := by
          rw [coe_insert]
          exact hcompl.insert (fun w hw hn => (G.compl_adj v w).mpr
            ⟨hn, (mem_filter.mp (hS hw)).2⟩)
        have h := hi (insert v S) (insert_subset hv (hS.trans hB))
          (G.isClique_compl.mp hinsert)
        rwa [card_insert_of_notMem hmem, Nat.add_le_add_iff_right] at h)
      have hcard : A.card + B.card = U.card - 1 := by
        dsimp [A, B]
        rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
      have hcards : U.card = A.card + B.card + 1 := by
        have := card_pos.mpr (show U.Nonempty from ⟨v, hv⟩)
        omega
      rw [hcards, Nat.cast_add, Nat.cast_add, Nat.cast_one, ramseyWeight_succ_succ hx]
      linarith

-- The same weight bounds the number of neighborhoods of size at most b.
private lemma card_small_subsets_le_ramseyWeight {V : Type*} (I : Finset V)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (b : ℕ) :
    ((I.powerset.filter fun P => P.card ≤ b).card : ℝ) ≤ ramseyWeight x I.card b := by
  classical
  let F := I.powerset.filter fun P => P.card ≤ b
  have hsum : (∑ P ∈ I.powerset, x ^ P.card) = (1 + x) ^ I.card := by
    simpa only [prod_const] using (Finset.prod_one_add (f := fun _ : V => x) I).symm
  have h : (F.card : ℝ) * x ^ b ≤ (1 + x) ^ I.card := calc
    _ = ∑ _P ∈ F, x ^ b := by simp
    _ ≤ ∑ P ∈ F, x ^ P.card := by
      apply sum_le_sum
      intro P hP
      exact pow_le_pow_of_le_one hx.le hx1 (mem_filter.mp hP).2
    _ ≤ ∑ P ∈ I.powerset, x ^ P.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := hsum
  change (F.card : ℝ) ≤ _
  apply ((le_div_iff₀ (pow_pos hx b)).mpr h).trans
  rw [div_eq_mul_inv, ← inv_pow, ramseyWeight]
  gcongr
  linarith

private noncomputable def neighborsIn {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (v : V) : Finset V := by
  classical
  exact S.filter (G.Adj v)

private lemma mem_neighborsIn {V : Type*} {G : SimpleGraph V} {S : Finset V} {v u : V} :
    u ∈ neighborsIn G S v ↔ u ∈ S ∧ G.Adj v u := by
  classical
  exact mem_filter

private lemma neighborsIn_subset {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    neighborsIn G S v ⊆ S := fun _ h => (mem_neighborsIn.mp h).1

private lemma sum_neighborsIn_comm {V : Type*} (G : SimpleGraph V) (I Y : Finset V) :
    (∑ v ∈ Y, (neighborsIn G I v).card) = ∑ u ∈ I, (neighborsIn G Y u).card := by
  classical
  have hcard (S : Finset V) (v : V) :
      (neighborsIn G S v).card = ∑ u ∈ S, if G.Adj v u then 1 else 0 := by
    rw [sum_boole]
    rfl
  simp only [hcard]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [G.adj_comm]

private lemma card_mul_threshold_le_sum {V : Type*} (U : Finset V) (f : V → ℕ)
    (k d : ℕ) :
    d * (U.filter fun v => ¬ k * f v ≤ d).card ≤ k * ∑ v ∈ U, f v := by
  let Z := U.filter fun v => ¬ k * f v ≤ d
  change d * Z.card ≤ _
  calc
    _ = ∑ _v ∈ Z, d := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ Z, k * f v := sum_le_sum fun _ hv => Nat.le_of_lt
      (Nat.lt_of_not_ge (mem_filter.mp hv).2)
    _ ≤ ∑ v ∈ U, k * f v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)
    _ = _ := (mul_sum ..).symm

private lemma exists_largest_indep {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    ∃ I : Finset V, I ⊆ W ∧ G.IsIndepSet I ∧
      ∀ S : Finset V, S ⊆ W → G.IsIndepSet S → S.card ≤ I.card := by
  classical
  let F : Finset (Finset V) := W.powerset.filter fun S => G.IsIndepSet (S : Set V)
  have hF : F.Nonempty := ⟨∅, by simp [F, SimpleGraph.isIndepSet_iff]⟩
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image card hF
  refine ⟨I, mem_powerset.mp (mem_filter.mp hI).1, (mem_filter.mp hI).2, ?_⟩
  intro S hS hs
  exact hmax S (mem_filter.mpr ⟨mem_powerset.mpr hS, hs⟩)

private lemma indep_card_le_of_same_neighbors {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (I W S P : Finset V) (hI : I ⊆ W) (hi : G.IsIndepSet I)
    (hmax : ∀ T : Finset V, T ⊆ W → G.IsIndepSet T → T.card ≤ I.card)
    (hS : S ⊆ W \ I) (hs : G.IsIndepSet S)
    (hP : P ⊆ I) (heq : ∀ v ∈ S, neighborsIn G I v = P) :
    S.card ≤ P.card := by
  classical
  have hsub : I \ P ⊆ I := sdiff_subset
  have hdis : Disjoint S (I \ P) := by
    rw [disjoint_left]
    exact fun v hv hv' => (mem_sdiff.mp (hS hv)).2 (hsub hv')
  have hindep : G.IsIndepSet (↑(S ∪ (I \ P)) : Set V) := by
    rw [coe_union, SimpleGraph.isIndepSet_iff, Set.pairwise_union]
    refine ⟨hs, hi.mono hsub, ?_⟩
    intro u hu v hv _
    have hv' := mem_sdiff.mp hv
    have hna : ¬ G.Adj u v := fun ha => hv'.2
      (heq u hu ▸ mem_neighborsIn.mpr ⟨hv'.1, ha⟩)
    exact ⟨hna, fun ha => hna ha.symm⟩
  have h := hmax _ (union_subset (hS.trans sdiff_subset) (hsub.trans hI)) hindep
  have hc := card_sdiff_add_card_eq_card hP
  rw [card_union_of_disjoint hdis] at h
  omega

-- Each fiber has small independence number, since an independent set in the
-- fiber can replace the common neighbors in I.
private lemma card_le_ramseyWeight_mul {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (I W Y : Finset V) (hI : I ⊆ W) (hi : G.IsIndepSet I)
    (hmax : ∀ T : Finset V, T ⊆ W → G.IsIndepSet T → T.card ≤ I.card)
    (hY : Y ⊆ W \ I) (a b : ℕ)
    (hc : ∀ S : Finset V, S ⊆ W → G.IsClique S → S.card ≤ a)
    (hn : ∀ v ∈ Y, (neighborsIn G I v).card ≤ b)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (Y.card : ℝ) ≤ ramseyWeight x I.card b * ramseyWeight x a b := by
  classical
  let f := neighborsIn G I
  have hImage : Y.image f ⊆ I.powerset.filter (fun P => P.card ≤ b) := by
    intro P hP
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hP
    exact mem_filter.mpr ⟨mem_powerset.mpr (neighborsIn_subset G I v), hn v hv⟩
  have hImageCard : ((Y.image f).card : ℝ) ≤
      ((I.powerset.filter fun P => P.card ≤ b).card : ℝ) := by
    exact_mod_cast card_le_card hImage
  have hFiber : ∀ P ∈ Y.image f, ((Y.filter fun v => f v = P).card : ℝ) ≤
      ramseyWeight x a b := by
    intro P hP
    let U := Y.filter fun v => f v = P
    have hUY : U ⊆ Y := filter_subset _ _
    obtain ⟨hPI, hPb⟩ := mem_filter.mp (hImage hP)
    have h := card_add_one_le_ramseyWeight G hx a b U
      (fun S hS => hc S ((hS.trans hUY).trans (hY.trans sdiff_subset))) (by
        intro S hS hs
        exact (indep_card_le_of_same_neighbors G I W S P hI hi hmax
          ((hS.trans hUY).trans hY) hs (mem_powerset.mp hPI)
          (fun v hv => (mem_filter.mp (hS hv)).2)).trans hPb)
    exact le_trans (by linarith : (U.card : ℝ) ≤ (U.card : ℝ) + 1) h
  calc
    _ = ∑ P ∈ Y.image f, ((Y.filter fun v => f v = P).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image f Y
    _ ≤ ∑ _P ∈ Y.image f, ramseyWeight x a b := sum_le_sum hFiber
    _ = ((Y.image f).card : ℝ) * ramseyWeight x a b := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hImageCard.trans (card_small_subsets_le_ramseyWeight I hx hx1 b))
      (le_trans zero_le_one (ramseyWeight_one_le hx a b))

private lemma ramseyWeight_le_pow {B t a b : ℕ} (hB : 0 < B)
    (ha : a ≤ B * t) (hb : (2 * B + 1) * b ≤ t) :
    ramseyWeight ((2 : ℝ) * B)⁻¹ a b ≤ (2 : ℝ) ^ (2 * t) := by
  let x : ℝ := ((2 : ℝ) * B)⁻¹
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hx : 0 < x := by dsimp [x]; positivity
  have hBx : (B : ℝ) * x = 1 / 2 := by
    dsimp [x]
    field_simp
  have hinv : 1 - x ≤ (1 + x)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg x]
  have hbern := one_add_mul_sub_le_pow (a := (1 + x)⁻¹)
    (by have := inv_pos.mpr (show 0 < 1 + x by positivity); linarith) B
  have hhalf : (1 / 2 : ℝ) ≤ ((1 + x)⁻¹) ^ B := by
    nlinarith [mul_le_mul_of_nonneg_left hinv hBr.le]
  rw [inv_pow, ← one_div] at hhalf
  have hpow : (1 + x) ^ B ≤ 2 := by
    have := (le_div_iff₀ (by positivity)).mp hhalf
    linarith
  have hfirst : (1 + x) ^ a ≤ 2 ^ t := calc
    _ ≤ (1 + x) ^ (B * t) := pow_le_pow_right₀ (by linarith) ha
    _ = ((1 + x) ^ B) ^ t := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hpow t
  have hsecond : (1 + x⁻¹) ^ b ≤ 2 ^ t := by
    have hc : 1 + x⁻¹ = ((2 * B + 1 : ℕ) : ℝ) := by
      push_cast
      simp [x, add_comm]
    calc
      _ = ((2 * B + 1 : ℕ) : ℝ) ^ b := by rw [hc]
      _ ≤ ((2 : ℝ) ^ (2 * B + 1)) ^ b := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast (Nat.lt_pow_self (n := 2 * B + 1) (a := 2) (by decide)).le
      _ = (2 : ℝ) ^ ((2 * B + 1) * b) := (pow_mul ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb
  change (1 + x) ^ a * (1 + x⁻¹) ^ b ≤ _
  rw [two_mul, pow_add]
  exact mul_le_mul hfirst hsecond (by positivity) (by positivity)

-- The Erdős–Szemerédi argument, with the neighborhood classes counted by weights.
-- See https://www.math.tau.ac.il/~asafico/topics-15/topics.pdf, section 5.1.
private lemma sparse_homogeneous {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (B t : ℕ) (hB : 0 < B) (ht : 0 < t)
    (hsize : 4 * (B * t) ≤ U.card) (hlarge : 8 * 2 ^ (4 * t) < U.card)
    (hdensity : 2 * (8 * B * (2 * B + 1)) *
      (∑ v ∈ U, (neighborsIn G U v).card) ≤ U.card * U.card) :
    ∃ S : Finset V, B * t ≤ S.card ∧ (G.IsClique S ∨ G.IsIndepSet S) := by
  classical
  let m := U.card
  let c := 2 * B + 1
  let A := 8 * B * c
  let d := fun v => (neighborsIn G U v).card
  -- At least half the vertices have degree at most m / A.
  let W := U.filter fun v => A * d v ≤ m
  let Bad := U.filter fun v => ¬ A * d v ≤ m
  have hm : 0 < m := by dsimp [m]; omega
  have hBad : 2 * Bad.card ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      m * (2 * Bad.card) = 2 * (m * Bad.card) := by ring
      _ ≤ 2 * (A * ∑ v ∈ U, d v) :=
        Nat.mul_le_mul_left _ (card_mul_threshold_le_sum U d A m)
      _ = (2 * A) * ∑ v ∈ U, d v := (mul_assoc ..).symm
      _ ≤ m * m := hdensity
  have hW : m ≤ 2 * W.card := by
    have hpart : W.card + Bad.card = m := card_filter_add_card_filter_not _
    omega
  obtain ⟨I, hI, hi, hmax⟩ := exists_largest_indep G W
  by_contra hex
  have hIcard : I.card ≤ B * t := by
    by_contra! h
    exact hex ⟨I, h.le, Or.inr hi⟩
  have hc : ∀ S : Finset V, S ⊆ W → G.IsClique S → S.card ≤ B * t := by
    intro S _ hs
    by_contra! h
    exact hex ⟨S, h.le, Or.inl hs⟩
  -- Count cross edges from I to discard vertices with too many neighbors in I.
  let X := W \ I
  let Y := X.filter fun v => c * (neighborsIn G I v).card ≤ t
  let Z := X.filter fun v => ¬ c * (neighborsIn G I v).card ≤ t
  have hsum : A * (∑ v ∈ X, (neighborsIn G I v).card) ≤ m * I.card := by
    rw [sum_neighborsIn_comm, mul_sum]
    calc
      _ ≤ ∑ u ∈ I, A * d u := by
        apply sum_le_sum
        intro u _
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro v hv
        obtain ⟨hvX, hadj⟩ := mem_neighborsIn.mp hv
        exact mem_neighborsIn.mpr ⟨filter_subset _ _ (mem_sdiff.mp hvX).1, hadj⟩
      _ ≤ ∑ _u ∈ I, m := sum_le_sum fun u hu => (mem_filter.mp (hI hu)).2
      _ = _ := by simp [Nat.mul_comm]
  have hZ : 8 * Z.card ≤ m := by
    have hth : t * Z.card ≤ c * ∑ v ∈ X, (neighborsIn G I v).card :=
      card_mul_threshold_le_sum X (fun v => (neighborsIn G I v).card) c t
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B * c * t by positivity)
    calc
      (B * c * t) * (8 * Z.card) = A * (t * Z.card) := by dsimp [A]; ring
      _ ≤ A * (c * ∑ v ∈ X, (neighborsIn G I v).card) := Nat.mul_le_mul_left _ hth
      _ = c * (A * ∑ v ∈ X, (neighborsIn G I v).card) := by ring
      _ ≤ c * (m * I.card) := Nat.mul_le_mul_left _ hsum
      _ ≤ c * (m * (B * t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hIcard)
      _ = (B * c * t) * m := by ring
  have hY : m ≤ 8 * Y.card := by
    have hpart : Y.card + Z.card = X.card := card_filter_add_card_filter_not _
    have hpart' : X.card + I.card = W.card := card_sdiff_add_card_eq_card hI
    change 4 * (B * t) ≤ m at hsize
    omega
  let b := t / c
  have hb : c * b ≤ t := by simpa [b, mul_comm] using Nat.div_mul_le_self t c
  have hn : ∀ v ∈ Y, (neighborsIn G I v).card ≤ b := by
    intro v hv
    apply (Nat.le_div_iff_mul_le (show 0 < c by dsimp [c]; omega)).mpr
    rw [mul_comm]
    exact (mem_filter.mp hv).2
  let x : ℝ := ((2 : ℝ) * B)⁻¹
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [← one_div, div_le_iff₀ (by positivity)]
    linarith
  have hbound := card_le_ramseyWeight_mul G I W Y hI hi hmax
    (filter_subset _ _) (B * t) b hc hn hx hx1
  have hsmall : (Y.card : ℝ) ≤ (2 : ℝ) ^ (4 * t) := calc
    _ ≤ _ := hbound
    _ ≤ (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (2 * t) :=
      mul_le_mul (ramseyWeight_le_pow hB hIcard hb) (ramseyWeight_le_pow hB le_rfl hb)
        (le_trans zero_le_one (ramseyWeight_one_le hx _ _)) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega
  have hnsmall : Y.card ≤ 2 ^ (4 * t) := by exact_mod_cast hsmall
  exact (not_lt_of_ge (hY.trans (Nat.mul_le_mul_left 8 hnsmall))) hlarge

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R3.H2 := by
  classical
  intro M hM
  let B := 16 * M
  have hB : 0 < B := by dsimp [B]; omega
  refine ⟨2 * (8 * B * (2 * B + 1)), by dsimp [B]; nlinarith, 2 ^ (8 * B), ?_⟩
  intro m hm H hd
  let l := Nat.log 2 m
  let t := l / 8
  have hBl : 8 * B ≤ l := Nat.le_log_of_pow_le (by decide) hm
  have hBt : B ≤ t := by omega
  have ht : 0 < t := hB.trans_le hBt
  have hmt : 2 ^ l ≤ m :=
    Nat.pow_log_le_self _ (Nat.ne_of_gt ((Nat.pow_pos (by decide : 0 < 2)).trans_le hm))
  have hsize : 4 * (B * t) ≤ m := calc
    _ ≤ 4 * (2 ^ t * 2 ^ t) := by
      have h := (Nat.lt_pow_self (n := t) (a := 2) (by decide)).le
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hBt.trans h) h)
    _ = 2 ^ (2 + 2 * t) := by rw [pow_add, two_mul t, pow_add]; rfl
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := hmt
  have hlarge : 8 * 2 ^ (4 * t) < m := calc
    _ = 2 ^ (3 + 4 * t) := by rw [pow_add]; rfl
    _ < 2 ^ l := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ _ := hmt
  have hdensity : 2 * (8 * B * (2 * B + 1)) *
      (∑ v : Fin m, (neighborsIn H univ v).card) ≤ m * m := by
    simpa only [neighborsIn] using hd
  obtain ⟨S, hS, hhom⟩ := sparse_homogeneous H univ B t hB ht
    (by simpa using hsize) (by simpa using hlarge) (by simpa using hdensity)
  have hlog : l + 1 ≤ 16 * t := by omega
  refine ⟨S, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left M hlog).trans (by simpa [B, mul_assoc, mul_left_comm] using hS)
  · rcases hhom with hc | hi
    · exact Or.inl (fun u hu v hv => hc hu hv)
    · refine Or.inr (fun u hu v hv => ?_)
      by_cases huv : u = v
      · subst v
        exact H.irrefl
      · exact hi hu hv huv
