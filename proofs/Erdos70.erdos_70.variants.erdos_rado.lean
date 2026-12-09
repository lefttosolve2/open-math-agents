import FormalConjectures.ErdosProblems.«70»

/-!
# Erdős Problem 70, Erdős–Rado partial result: ℝ → (ω + n, 4)³

Original proof following Erdős–Rado (1956), Thm 31:
* `ramsey2`, `ramsey3`: infinite Ramsey for pairs and triples via decreasing-set iteration `chain_anti`.
* `exists_split`: uncountable sets split at a point into two uncountable halves.
* `tops`: builds `N` top points with an uncountable common red reservoir below them.
* `lemV`: either splits on an `m`-subset of tops or builds an `(ω + M)`-configuration blue to `L` tops.
* `main`, `erdos_rado_real`: derives `ℝ → (ω + n, 4)³`.
-/

namespace E70

open Set Ordinal Cardinal

abbrev InfSet := {S : Set ℕ // S.Infinite}

private lemma chain_anti {α β : Type*} (S : α → Set β) (step : α → α) (s₀ : α)
    (hsub : ∀ a, S (step a) ⊆ S a) {k l : ℕ} (hkl : k ≤ l) :
    S (step^[l] s₀) ⊆ S (step^[k] s₀) := by
  induction hkl with
  | refl => exact Subset.rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact (hsub _).trans ih

lemma inf_gt (S : Set ℕ) (hS : S.Infinite) : {x ∈ S | sInf S < x}.Infinite := by
  rw [show {x ∈ S | sInf S < x} = S \ Iic (sInf S) by ext x; simp [not_le]]
  exact hS.sdiff (finite_Iic _)

lemma iter_facts (F : InfSet → InfSet) (hF : ∀ S, (F S).1 ⊆ {x ∈ S.1 | sInf S.1 < x})
    (S0 : InfSet) :
    (∀ k l, k < l → sInf (F^[l] S0).1 ∈ (F (F^[k] S0)).1) ∧
    StrictMono (fun k => sInf (F^[k] S0).1) ∧ (∀ k, (F^[k] S0).1 ⊆ S0.1) := by
  have hsub (S : InfSet) : (F S).1 ⊆ S.1 := fun _ hx => (hF S hx).1
  have h1 (k l : ℕ) (hkl : k < l) : sInf (F^[l] S0).1 ∈ (F (F^[k] S0)).1 := by
    rw [← Function.iterate_succ_apply' F]
    exact chain_anti (fun S => S.1) F S0 hsub hkl (Nat.sInf_mem (F^[l] S0).2.nonempty)
  refine ⟨h1, strictMono_nat_of_lt_succ fun k => (hF _ (h1 k (k + 1) (by omega))).2,
    fun k => by simpa using chain_anti (fun S => S.1) F S0 hsub (Nat.zero_le k)⟩

/-- Pigeonhole: an uncountable set covered by countably many pieces has an uncountable piece. -/
lemma pigeon {ι α : Type*} (S : Set α) (hS : ¬ S.Countable) (I : Set ι) (hI : I.Countable)
    (P : ι → α → Prop) (hP : ∀ y ∈ S, ∃ i ∈ I, P i y) :
    ∃ i ∈ I, ¬ {y ∈ S | P i y}.Countable := by
  by_contra! h
  exact hS ((hI.biUnion h).mono fun y hy => by
    obtain ⟨i, hi, hPi⟩ := hP y hy; exact mem_biUnion hi ⟨hy, hPi⟩)

lemma inf_fiber_on {κ : Type*} [Finite κ] (S : Set ℕ) (hS : S.Infinite) (col : ℕ → κ) :
    ∃ b, {k ∈ S | col k = b}.Infinite := by
  by_contra! h
  exact hS ((finite_iUnion h).subset fun k hk => mem_iUnion.2 ⟨col k, hk, rfl⟩)

lemma inf_fiber {κ : Type*} [Finite κ] (col : ℕ → κ) : ∃ b, {k | col k = b}.Infinite := by
  obtain ⟨b, hb⟩ := inf_fiber_on univ infinite_univ col
  exact ⟨b, by simpa using hb⟩

/-- Infinite Ramsey for pairs, finitely many colours. -/
theorem ramsey2 {κ : Type*} [Finite κ] (c : ℕ → ℕ → κ) (S : Set ℕ) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ b : κ, ∀ x ∈ T, ∀ y ∈ T, x < y → c x y = b := by
  classical
  have step : ∀ S : InfSet, ∃ b : κ, {x ∈ S.1 | sInf S.1 < x ∧ c (sInf S.1) x = b}.Infinite := fun S => by
    obtain ⟨b, hb⟩ := inf_fiber_on _ (inf_gt S.1 S.2) (c (sInf S.1))
    exact ⟨b, by simpa [and_assoc] using hb⟩
  let col : InfSet → κ := fun S => (step S).choose
  let F : InfSet → InfSet := fun S => ⟨_, (step S).choose_spec⟩
  let S0 : InfSet := ⟨S, hS⟩
  obtain ⟨h1, hmono, hsub⟩ := iter_facts F (fun S _ hx => ⟨hx.1, hx.2.1⟩) S0
  obtain ⟨b, hb⟩ := inf_fiber (fun k => col (F^[k] S0))
  refine ⟨(fun k => sInf (F^[k] S0).1) '' {k | col (F^[k] S0) = b}, ?_,
    hb.image hmono.injective.injOn, b, ?_⟩
  · rintro _ ⟨k, -, rfl⟩; exact hsub k (Nat.sInf_mem (F^[k] S0).2.nonempty)
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, -, rfl⟩ hlt
    exact (h1 k l (hmono.lt_iff_lt.mp hlt)).2.2.trans hk

/-- Infinite Ramsey for triples, two colours. -/
theorem ramsey3 (c : ℕ → ℕ → ℕ → Prop) (S : Set ℕ) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ b : Bool,
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → (c x y z ↔ b = true) := by
  classical
  have step : ∀ S : InfSet, ∃ T ⊆ {x ∈ S.1 | sInf S.1 < x}, T.Infinite ∧ ∃ b : Bool,
      ∀ x ∈ T, ∀ y ∈ T, x < y → (c (sInf S.1) x y ↔ b = true) := fun S => by
    obtain ⟨T, hT, hTi, b, hb⟩ := ramsey2 (fun x y => decide (c (sInf S.1) x y)) _ (inf_gt S.1 S.2)
    exact ⟨T, hT, hTi, b, fun x hx y hy hxy => by rw [← hb x hx y hy hxy]; simp⟩
  let F : InfSet → InfSet := fun S => ⟨(step S).choose, (step S).choose_spec.2.1⟩
  let col : InfSet → Bool := fun S => (step S).choose_spec.2.2.choose
  have hFc : ∀ S, ∀ x ∈ (F S).1, ∀ y ∈ (F S).1, x < y → (c (sInf S.1) x y ↔ col S = true) :=
    fun S => (step S).choose_spec.2.2.choose_spec
  let S0 : InfSet := ⟨S, hS⟩
  obtain ⟨h1, hmono, hsub⟩ := iter_facts F (fun S => (step S).choose_spec.1) S0
  obtain ⟨b, hb⟩ := inf_fiber (fun k => col (F^[k] S0))
  refine ⟨(fun k => sInf (F^[k] S0).1) '' {k | col (F^[k] S0) = b}, ?_,
    hb.image hmono.injective.injOn, b, ?_⟩
  · rintro _ ⟨k, -, rfl⟩; exact hsub k (Nat.sInf_mem (F^[k] S0).2.nonempty)
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, -, rfl⟩ _ ⟨m, -, rfl⟩ hlt hlt'
    have hkl := hmono.lt_iff_lt.mp hlt
    have := hFc _ _ (h1 k l hkl) _ (h1 k m (hkl.trans (hmono.lt_iff_lt.mp hlt'))) hlt'
    simp only [mem_ofPred_eq] at hk
    rwa [← hk]

lemma enum (T : Set ℕ) (hT : T.Infinite) : ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, g n ∈ T :=
  ⟨Nat.nth (· ∈ T), Nat.nth_strictMono hT, Nat.nth_mem_of_infinite hT⟩

/-- An uncountable set of reals can be split by a point into two uncountable parts. -/
theorem exists_split (U : Set ℝ) (hU : ¬ U.Countable) :
    ∃ p, ¬ (U ∩ Iio p).Countable ∧ ¬ (U ∩ Ioi p).Countable := by
  by_contra! hcon
  let A : Set ℝ := ⋃ q : ℚ, ⋃ (_ : (U ∩ Iio (q : ℝ)).Countable), U ∩ Iio (q : ℝ)
  let B : Set ℝ := ⋃ q : ℚ, ⋃ (_ : (U ∩ Ioi (q : ℝ)).Countable), U ∩ Ioi (q : ℝ)
  have hA : A.Countable := countable_iUnion fun _ => countable_iUnion fun h => h
  have hB : B.Countable := countable_iUnion fun _ => countable_iUnion fun h => h
  have hC : (U \ (A ∪ B)).Subsingleton := by
    intro u hu u' hu'
    by_contra hne
    wlog hlt : u < u' generalizing u u'
    · exact this hu' hu (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨q, huq, hqu'⟩ := exists_rat_btwn hlt
    rcases or_iff_not_imp_left.2 (hcon q) with hq | hq
    · exact hu.2 (Or.inl (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hu.1, huq⟩⟩))
    · exact hu'.2 (Or.inr (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hu'.1, hqu'⟩⟩))
  exact hU (((hA.union hB).union hC.countable).mono fun u hu => by
    by_cases m : u ∈ A ∪ B <;> [exact Or.inl m; exact Or.inr ⟨hu, m⟩])

theorem exists_embed (n : ℕ) (x : ℕ → ℝ) (y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) :
    ∃ e : (ω + (n : Ordinal.{0})).ToType ↪o ℝ, Set.range e = Set.range x ∪ Set.range y := by
  have ht : type (Sum.Lex (· < · : ℕ → ℕ → Prop) (· < · : Fin n → Fin n → Prop)) = ω + n := by
    rw [type_sum_lex, type_nat_lt, type_fin]
  obtain ⟨r⟩ : Nonempty ((· < · : (ω + (n : Ordinal.{0})).ToType → _ → Prop) ≃r
      (Sum.Lex (· < · : ℕ → ℕ → Prop) (· < · : Fin n → Fin n → Prop))) := by
    rw [← Ordinal.type_eq, type_toType, ht]
  let g : ℕ ⊕ Fin n → ℝ := Sum.elim x y
  have hg : ∀ a b, Sum.Lex (· < ·) (· < ·) a b → g a < g b := by
    rintro (a | a) (b | b) hab
    · exact hx (Sum.lex_inl_inl.mp hab)
    · exact hxy a b
    · exact absurd hab Sum.lex_inr_inl
    · exact hy (Sum.lex_inr_inr.mp hab)
  refine ⟨OrderEmbedding.ofStrictMono (fun u => g (r u))
    (fun _ _ huv => hg _ _ (r.map_rel_iff.mpr huv)), ?_⟩
  change Set.range (g ∘ r) = Set.range x ∪ Set.range y
  rw [r.surjective.range_comp]
  ext t; simp [g]

lemma nonempty_of_unc {S : Set ℝ} (h : ¬ S.Countable) : S.Nonempty :=
  Set.nonempty_iff_ne_empty.2 fun h' => h (h' ▸ countable_empty)

lemma exists_pt_below (W : Set ℝ) (hW : ¬ W.Countable) : ∃ p ∈ W, ¬ (W ∩ Iio p).Countable := by
  obtain ⟨s, hs1, hs2⟩ := exists_split W hW
  obtain ⟨p, hp⟩ := nonempty_of_unc hs2
  exact ⟨p, hp.1, fun h => hs1 (h.mono (by intro _ hu; exact ⟨hu.1, show _ < p from lt_trans hu.2 hp.2⟩))⟩

lemma exists_pt_above (W : Set ℝ) (hW : ¬ W.Countable) : ∃ p ∈ W, ¬ (W ∩ Ioi p).Countable := by
  obtain ⟨s, hs1, hs2⟩ := exists_split W hW
  obtain ⟨p, hp⟩ := nonempty_of_unc hs1
  exact ⟨p, hp.1, fun h => hs2 (h.mono (by intro _ hu; exact ⟨hu.1, show p < _ from lt_trans hp.2 hu.2⟩))⟩

variable (r : ℝ → ℝ → ℝ → Prop)

def K4free : Prop :=
  ∀ a b c d : ℝ, a < b → b < c → c < d → r a b c ∨ r a b d ∨ r a c d ∨ r b c d

def RedSet (S : Set ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → r a b c

def RedOm (n : ℕ) : Prop :=
  ∃ x : ℕ → ℝ, ∃ T : Finset ℝ, StrictMono x ∧ T.card = n ∧ (∀ i, ∀ t ∈ T, x i < t) ∧
    RedSet r (range x ∪ ↑T)

def D (Z : Finset ℝ) : Set ℝ :=
  {u | (∀ z ∈ Z, u < z) ∧ ∀ z ∈ Z, ∀ z' ∈ Z, z < z' → r u z z'}

variable {r}

lemma k4_false {a b c d : ℝ} (hK : K4free r) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : ¬ r a b c) (h2 : ¬ r a b d) (h3 : ¬ r a c d) (h4 : ¬ r b c d) : False := by
  rcases hK a b c d hab hbc hcd with h | h | h | h <;> contradiction

lemma red_subseq (hK : K4free r) (x : ℕ → ℝ) (hx : StrictMono x) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j k, i < j → j < k → r (x (g i)) (x (g j)) (x (g k)) := by
  obtain ⟨T, -, hT, b, hb⟩ := ramsey3 (fun i j k => r (x i) (x j) (x k)) univ infinite_univ
  obtain ⟨g, hg, hgT⟩ := enum T hT
  have hb' {i j k} (hij : i < j) (hjk : j < k) : r (x (g i)) (x (g j)) (x (g k)) ↔ b = true :=
    hb _ (hgT i) _ (hgT j) _ (hgT k) (hg hij) (hg hjk)
  cases b with
  | false =>
    exfalso
    have e {i j k} (hij : i < j) (hjk : j < k) (h : r (x (g i)) (x (g j)) (x (g k))) : False := by
      have := (hb' hij hjk).1 h; simp at this
    exact k4_false hK (hx (hg (show 0 < 1 by omega))) (hx (hg (show 1 < 2 by omega)))
      (hx (hg (show 2 < 3 by omega))) (e (by omega) (by omega)) (e (by omega) (by omega))
      (e (by omega) (by omega)) (e (by omega) (by omega))
  | true => exact ⟨g, hg, fun i j k hij hjk => (hb' hij hjk).2 rfl⟩

/-- Tops: for every `N` there is a red `N`-set `Z` with uncountably many points below it red
with every pair of `Z`. -/
theorem tops (hK : K4free r) (N : ℕ) :
    ∃ Z : Finset ℝ, Z.card = N ∧ RedSet r ↑Z ∧ ¬ (D r Z).Countable := by
  classical
  let St := {W : Set ℝ // ¬ W.Countable} × Finset ℝ
  have hpt : ∀ s : St, ∃ p ∈ s.1.1, ¬ (s.1.1 ∩ Iio p).Countable := fun s => exists_pt_below s.1.1 s.1.2
  let pt : St → ℝ := fun s => (hpt s).choose
  have hfib : ∀ s : St, ∃ k : (↥s.2 → Bool),
      ¬ {u ∈ s.1.1 ∩ Iio (pt s) | (fun a : ↥s.2 => decide (r u (pt s) a)) = k}.Countable :=
    fun s => by
      obtain ⟨k, -, hk⟩ := pigeon _ (hpt s).choose_spec.2 (univ : Set (↥s.2 → Bool))
        (countable_univ_iff.2 inferInstance) (fun k u => (fun a : ↥s.2 => decide (r u (pt s) a)) = k)
        (fun u _ => ⟨_, mem_univ _, rfl⟩)
      exact ⟨k, hk⟩
  let step : St → St := fun s => (⟨_, (hfib s).choose_spec⟩, insert (pt s) s.2)
  let s0 : St := (⟨univ, not_countable_univ⟩, ∅)
  let st : ℕ → St := fun n => step^[n] s0
  let p : ℕ → ℝ := fun n => pt (st n)
  have W_sub (s : St) : (step s).1.1 ⊆ s.1.1 := fun _ hu => hu.1.1
  have p_mem (n : ℕ) : p n ∈ (st n).1.1 := (hpt (st n)).choose_spec.1
  have st_succ (n : ℕ) : st (n + 1) = step (st n) := Function.iterate_succ_apply' _ _ _
  have p_anti : StrictAnti p := strictAnti_nat_of_succ_lt fun n =>
    (st_succ n ▸ p_mem (n + 1)).1.2
  have prev_mem : ∀ i n, i < n → p i ∈ (st n).2 := by
    intro i n hin
    induction n with
    | zero => omega
    | succ n ih =>
      rw [st_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hin with h | rfl
      · exact Finset.mem_insert_of_mem (ih h)
      · exact Finset.mem_insert_self _ _
  have fib : ∀ j, ∀ u ∈ (st (j + 1)).1.1, ∀ v ∈ (st (j + 1)).1.1, ∀ i < j,
      (r u (p j) (p i) ↔ r v (p j) (p i)) := fun j u hu v hv i hij => by
    rw [st_succ] at hu hv
    have e1 := congrFun hu.2 ⟨p i, prev_mem i j hij⟩
    have e2 := congrFun hv.2 ⟨p i, prev_mem i j hij⟩
    simp only at e1 e2; rw [← e2] at e1; simpa using e1
  let C : ℕ → ℕ → Prop := fun i j => r (p (j + 1)) (p j) (p i)
  have hC : ∀ i j k, i < j → j < k → (r (p k) (p j) (p i) ↔ C i j) := fun i j k hij hjk =>
    fib j _ (chain_anti (fun s => s.1.1) step s0 W_sub hjk (p_mem k)) _ (p_mem (j + 1)) i hij
  obtain ⟨T, -, hT, b, hb⟩ := ramsey2 (fun i j => decide (C i j)) univ infinite_univ
  have hb' : ∀ i ∈ T, ∀ j ∈ T, i < j → (C i j ↔ b = true) := fun i hi j hj hij => by
    rw [← hb i hi j hj hij]; simp
  cases b with
  | false =>
    exfalso
    obtain ⟨g, hg, hgT⟩ := enum T hT
    have e {a b c : ℕ} (hab : a < b) (hbc : b < c) (h : r (p (g c)) (p (g b)) (p (g a))) : False := by
      simpa using (hb' _ (hgT a) _ (hgT b) (hg hab)).1 ((hC _ _ _ (hg hab) (hg hbc)).1 h)
    exact k4_false hK (p_anti (hg (show 2 < 3 by omega))) (p_anti (hg (show 1 < 2 by omega)))
      (p_anti (hg (show 0 < 1 by omega))) (e (by omega) (by omega)) (e (by omega) (by omega))
      (e (by omega) (by omega)) (e (by omega) (by omega))
  | true =>
    obtain ⟨F, hFT, hFc⟩ := hT.exists_subset_card_eq N
    refine ⟨F.image p, by rw [Finset.card_image_of_injective _ p_anti.injective, hFc], ?_, ?_⟩
    · intro a ha b hb c hc hab hbc
      simp only [Finset.coe_image, mem_image, Finset.mem_coe] at ha hb hc
      obtain ⟨k, hk, rfl⟩ := ha; obtain ⟨j, hj, rfl⟩ := hb; obtain ⟨i, hi, rfl⟩ := hc
      have hij : i < j := (StrictAnti.lt_iff_gt p_anti).mp hbc
      exact (hC i j k hij ((StrictAnti.lt_iff_gt p_anti).mp hab)).2 ((hb' i (hFT hi) j (hFT hj) hij).2 rfl)
    · refine fun hcount => (st (F.sup id + 1)).1.2 (hcount.mono fun u hu => ?_)
      have hbelow {j} (hj : j ∈ F) : u ∈ (st (j + 1)).1.1 :=
        chain_anti (fun s => s.1.1) step s0 W_sub (Nat.succ_le_succ (Finset.le_sup (f := id) hj)) hu
      refine ⟨fun z hz => ?_, fun z hz z' hz' hzz' => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact (st_succ j ▸ hbelow hj).1.2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz'
        have hij : i < j := (StrictAnti.lt_iff_gt p_anti).mp hzz'
        exact (fib j _ (hbelow hj) _ (p_mem (j + 1)) i hij).2 ((hb' i (hFT hi) j (hFT hj) hij).2 rfl)

variable (r)

def Splits (m : ℕ) (Z : Finset ℝ) (E : Set ℝ) : Prop :=
  ∃ h ∈ E, ∃ Z' ⊆ Z, Z'.card = m ∧ ¬ {y ∈ E | h < y ∧ ∀ z ∈ Z', r h y z}.Countable

def PB (S : Set ℝ) (z : ℝ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a < b → ¬ r a b z

def NN (m : ℕ) : ℕ → ℕ → ℕ
  | 0, L => L + m - 1
  | M + 1, L => NN m M (L + (M + 1) * (m - 1))

variable {r}

/-- Lemma V. With at least `NN m M L` tops, an uncountable `E` either splits or contains an
`ω + M` configuration and at least `L` tops each blue with every pair of that configuration. -/
theorem lemV (m : ℕ) : ∀ M L (Z : Finset ℝ), NN m M L ≤ Z.card → ∀ E : Set ℝ, ¬ E.Countable →
    Splits r m Z E ∨ ∃ x : ℕ → ℝ, ∃ T : Finset ℝ, ∃ ZH ⊆ Z, StrictMono x ∧ (∀ i, x i ∈ E) ∧
      ↑T ⊆ E ∧ T.card = M ∧ (∀ i, ∀ t ∈ T, x i < t) ∧ L ≤ ZH.card ∧
      ∀ z ∈ ZH, PB r (range x ∪ ↑T) z := by
  classical
  intro M
  induction M with
  | zero =>
    intro L Z hN E hE
    by_cases hs : Splits r m Z E
    · exact Or.inl hs
    right
    let X : ℝ → Set ℝ := fun h => {y ∈ E | h < y ∧ m ≤ (Z.filter (fun z => r h y z)).card}
    have exc : ∀ h ∈ E, (X h).Countable := fun h hh => by
      by_contra hc; apply hs
      obtain ⟨Z', hZ', hZ'c⟩ := pigeon _ hc (Z.powersetCard m : Set (Finset ℝ))
        (Finset.countable_toSet _) (fun Z' y => ∀ z ∈ Z', r h y z) fun y hy => by
          obtain ⟨Z', hsub, hcard⟩ := Finset.exists_subset_card_eq hy.2.2
          exact ⟨Z', Finset.mem_powersetCard.2 ⟨hsub.trans (Finset.filter_subset _ _), hcard⟩,
            fun z hz => (Finset.mem_filter.1 (hsub hz)).2⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hZ'
      exact ⟨h, hh, Z', hZ'.1, hZ'.2, fun hc' => hZ'c (hc'.mono (by intro y hy; exact ⟨hy.1.1, hy.1.2.1, hy.2⟩))⟩
    let St := {W : Set ℝ // W ⊆ E ∧ ¬ W.Countable}
    have hpt : ∀ W : St, ∃ p ∈ W.1, ¬ (W.1 ∩ Ioi p).Countable := fun W => exists_pt_above W.1 W.2.2
    let pt : St → ℝ := fun W => (hpt W).choose
    have pt_mem : ∀ W : St, pt W ∈ W.1 := fun W => (hpt W).choose_spec.1
    let nxt : St → St := fun W => ⟨(W.1 ∩ Ioi (pt W)) \ X (pt W),
      fun y hy => W.2.1 hy.1.1, fun hc => (hpt W).choose_spec.2 <|
        (hc.union (exc _ (W.2.1 (pt_mem W)))).mono fun y hy =>
          if h : y ∈ X (pt W) then Or.inr h else Or.inl ⟨hy, h⟩⟩
    let s0 : St := ⟨E, subset_rfl, hE⟩
    let Wn : ℕ → St := fun n => nxt^[n] s0
    let x : ℕ → ℝ := fun n => pt (Wn n)
    have xE : ∀ n, x n ∈ E := fun n => (Wn n).2.1 (pt_mem _)
    have pair : ∀ i j, i < j → x i < x j ∧ ¬ m ≤ (Z.filter (fun z => r (x i) (x j) z)).card := fun i j hij => by
      have h := chain_anti (fun W => W.1) nxt s0 (fun _ _ hy => hy.1.1) hij (pt_mem _)
      rw [Function.iterate_succ_apply'] at h
      exact ⟨h.1.2, fun hm => h.2 ⟨xE j, h.1.2, hm⟩⟩
    have hx : StrictMono x := fun i j hij => (pair i j hij).1
    let B (i j : ℕ) : Finset ℝ := Z.filter (fun z => ¬ r (x i) (x j) z)
    have hB (i j : ℕ) (hij : i < j) : L ≤ (B i j).card := by
      have h1 := (pair i j hij).2
      have h2 := Finset.card_filter_add_card_filter_not (s := Z) (fun z => r (x i) (x j) z)
      simp only [NN] at hN; dsimp only [B]; omega
    let c : ℕ → ℕ → {s // s ∈ Z.powerset} := fun i j => ⟨B i j, Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩
    obtain ⟨T, -, hT, b, hb⟩ := ramsey2 c univ infinite_univ
    obtain ⟨g, hg, hgT⟩ := enum T hT
    have hb' (i j : ℕ) (hij : i < j) : B (g i) (g j) = b.1 :=
      congrArg Subtype.val (hb _ (hgT i) _ (hgT j) (hg hij))
    refine ⟨x ∘ g, ∅, b.1, Finset.mem_powerset.1 b.2, hx.comp hg, fun i => xE _, by simp,
      by simp, by simp, ?_, ?_⟩
    · rw [← hb' 0 1 (by omega)]; exact hB _ _ (hg (by omega))
    · intro z hz a ha b' hb'' hab
      simp only [Finset.coe_empty, union_empty, mem_range, Function.comp] at ha hb''
      obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb''
      rw [← hb' i j ((hx.comp hg).lt_iff_lt.mp hab)] at hz
      exact (Finset.mem_filter.1 hz).2
  | succ M ih =>
    intro L Z hN E hE
    obtain ⟨p, hp1, hp2⟩ := exists_split E hE
    rcases ih (L + (M + 1) * (m - 1)) Z hN (E ∩ Iio p) hp1 with ⟨h, hh, Z', hZ', hc, hun⟩ |
      ⟨x, T, ZH, hZH, hx, hxE, hTE, hTc, hxT, hLZ, hPB⟩
    · exact Or.inl ⟨h, hh.1, Z', hZ', hc, fun hcnt => hun (hcnt.mono (by intro _ hy; exact ⟨hy.1.1, hy.2⟩))⟩
    by_cases hs : Splits r m Z E
    · exact Or.inl hs
    right
    have hA : ∀ y : ℝ, ∃ κ : (↥ZH → Bool),
        {i | (fun z : ↥ZH => decide (r (x i) y z)) = κ}.Infinite := fun y => inf_fiber _
    choose κ hκ using hA
    choose i0 hi0 using fun y => (hκ y).nonempty
    let R (t y : ℝ) : Finset ℝ := ZH.filter (fun z => r t y z)
    let T' (y : ℝ) : Finset ℝ := insert (x (i0 y)) T
    let good (y : ℝ) : Prop := ∃ t ∈ T' y, m ≤ (R t y).card
    have hgood : {y ∈ E ∩ Ioi p | good y}.Countable := by
      by_contra hc; apply hs
      obtain ⟨⟨h, Z'⟩, hI, hun⟩ := pigeon _ hc ((range x ∪ ↑T) ×ˢ (Z.powersetCard m : Set (Finset ℝ)))
        (((countable_range x).union (Finset.countable_toSet T)).prod (Finset.countable_toSet _))
        (fun q y => ∀ z ∈ q.2, r q.1 y z) fun y ⟨_, t, ht, hm⟩ => by
          obtain ⟨Z', hsub, hcard⟩ := Finset.exists_subset_card_eq hm
          refine ⟨⟨t, Z'⟩, ⟨?_, ?_⟩, fun z hz => (Finset.mem_filter.1 (hsub hz)).2⟩
          · rcases Finset.mem_insert.mp ht with rfl | htT
            · exact Or.inl (mem_range_self _)
            · exact Or.inr htT
          · exact Finset.mem_powersetCard.2 ⟨hsub.trans ((Finset.filter_subset _ _).trans hZH), hcard⟩
      simp only [mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at hI
      have hhE : h ∈ E ∩ Iio p := by rcases hI.1 with ⟨i, rfl⟩ | ht <;> [exact hxE i; exact hTE ht]
      exact ⟨h, hhE.1, Z', hI.2.1, hI.2.2, fun hcnt => hun (hcnt.mono (by
        intro _ hy; exact ⟨hy.1.1.1, lt_trans (show h < p from hhE.2) hy.1.1.2, hy.2⟩))⟩
    obtain ⟨y, hyE, hyg⟩ : ∃ y ∈ E ∩ Ioi p, ¬ good y := by
      by_contra! h; exact hp2 (hgood.mono (by intro y hy; exact ⟨hy, h y hy⟩))
    simp only [good, not_exists, not_and, not_le] at hyg
    let Zy : Finset ℝ := ZH.filter (fun z => ∀ t ∈ T' y, ¬ r t y z)
    have hcov : ZH ⊆ Zy ∪ (T' y).biUnion (R · y) := fun z hz => by
      by_cases h : ∀ t ∈ T' y, ¬ r t y z
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, h⟩)
      · push Not at h; obtain ⟨t, ht, hrt⟩ := h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨hz, hrt⟩⟩)
    have hcard : L ≤ Zy.card := by
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le Zy ((T' y).biUnion (R · y))
      have h3 := Finset.card_biUnion_le_card_mul (T' y) (R · y) (m - 1) fun t ht => by have := hyg t ht; omega
      have h4 : (T' y).card ≤ M + 1 := (Finset.card_insert_le _ _).trans (by omega)
      have h5 : (T' y).card * (m - 1) ≤ (M + 1) * (m - 1) := Nat.mul_le_mul_right _ h4
      omega
    obtain ⟨g, hg, hgA⟩ := enum _ (hκ y)
    have hyT : y ∉ T := fun h => lt_asymm (show p < y from hyE.2) (show y < p from (hTE h).2)
    refine ⟨x ∘ g, insert y T, Zy, (Finset.filter_subset _ _).trans hZH, hx.comp hg,
      fun i => (hxE _).1, ?_, by rw [Finset.card_insert_of_notMem hyT, hTc], ?_, hcard, ?_⟩
    · intro t ht; rw [Finset.coe_insert] at ht
      rcases ht with rfl | ht <;> [exact hyE.1; exact (hTE ht).1]
    · intro i t ht; rcases Finset.mem_insert.1 ht with rfl | ht
      · exact lt_trans (hxE (g i)).2 hyE.2
      · exact hxT _ t ht
    · intro z hz a ha b hb hab
      have hzZ := Finset.mem_filter.1 hz
      rw [Finset.coe_insert, union_insert] at ha hb
      have sub {w} (hw : w ∈ range (x ∘ g) ∪ ↑T) : w ∈ range x ∪ ↑T := by
        rcases hw with ⟨i, rfl⟩ | hw <;> [exact Or.inl (mem_range_self _); exact Or.inr hw]
      rcases hb with rfl | hb'
      · rcases ha with rfl | ha'
        · exact absurd hab (lt_irrefl _)
        · rcases ha' with ⟨i, rfl⟩ | ha'
          · intro hred; exact hzZ.2 _ (Finset.mem_insert_self _ _) (by
              have e := (congrFun (hgA i) ⟨z, hzZ.1⟩).trans (congrFun (hi0 b) ⟨z, hzZ.1⟩).symm
              rw [decide_eq_decide] at e; exact e.mp hred)
          · exact hzZ.2 a (Finset.mem_insert_of_mem ha')
      · rcases ha with rfl | ha'
        · have hbp : b < p := by rcases hb' with ⟨j, rfl⟩ | hw <;> [exact (hxE _).2; exact (hTE hw).2]
          exact ((hyE.2.trans hab).trans hbp).false.elim
        · exact hPB z hzZ.1 a (sub ha') b (sub hb') hab

/-- Main theorem (Erdős–Rado): a triple colouring of `ℝ` with no blue `K₄` has a red `ω + m`. -/
theorem main (hK : K4free r) (m : ℕ) : RedOm r m := by
  classical
  by_contra hno
  obtain ⟨Z, hZc, hZred, hD⟩ := tops hK (NN m m 1)
  let St := {E : Set ℝ // E ⊆ D r Z ∧ ¬ E.Countable}
  have hsp : ∀ E : St, ∃ h ∈ E.1, ∃ Z' ⊆ Z, Z'.card = m ∧
      ¬ {y ∈ E.1 | h < y ∧ ∀ z ∈ Z', r h y z}.Countable := fun E => by
    rcases lemV m m 1 Z hZc.ge E.1 E.2.2 with hs | ⟨x, T, ZH, hZH, hx, hxE, hTE, hTc, hxT, hLZ, hPB⟩
    · exact hs
    · exfalso; apply hno
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < ZH.card)
      refine ⟨x, T, hx, hTc, hxT, fun a ha b hb c hc hab hbc => ?_⟩
      have hcE : c ∈ E.1 := by rcases hc with ⟨i, rfl⟩ | hc <;> [exact hxE i; exact hTE hc]
      rcases hK a b c z hab hbc ((E.2.1 hcE).1 z (hZH hz)) with h | h | h | h
      · exact h
      · exact absurd h (hPB z hz a ha b hb hab)
      · exact absurd h (hPB z hz a ha c hc (hab.trans hbc))
      · exact absurd h (hPB z hz b hb c hc hbc)
  choose hf hmem Zf hZsub hZcard hunc using hsp
  let nxt : St → St := fun E => ⟨{y ∈ E.1 | hf E < y ∧ ∀ z ∈ Zf E, r (hf E) y z},
    fun _ hy => E.2.1 hy.1, hunc E⟩
  let s0 : St := ⟨D r Z, subset_rfl, hD⟩
  let En : ℕ → St := fun n => nxt^[n] s0
  let h : ℕ → ℝ := fun n => hf (En n)
  have later (i j : ℕ) (hij : i < j) : h i < h j ∧ ∀ z ∈ Zf (En i), r (h i) (h j) z := by
    have hm := chain_anti (fun E => E.1) nxt s0 (fun _ _ hy => hy.1) hij (hmem (En j))
    rw [Function.iterate_succ_apply'] at hm
    exact hm.2
  have hmono : StrictMono h := fun i j hij => (later i j hij).1
  have hD' (n : ℕ) : h n ∈ D r Z := (En n).2.1 (hmem _)
  obtain ⟨b, hb⟩ := inf_fiber (fun n => (⟨Zf (En n), Finset.mem_powerset.2 (hZsub _)⟩ : {s // s ∈ Z.powerset}))
  obtain ⟨g, hg, hgI⟩ := enum _ hb
  obtain ⟨g', hg', hred⟩ := red_subseq hK (h ∘ g) (hmono.comp hg)
  let G := g ∘ g'
  have hG := hg.comp hg'
  have hZG n : Zf (En (G n)) = b.1 := congrArg Subtype.val (hgI (g' n))
  have hbZ := Finset.mem_powerset.1 b.2
  have above i t (ht : t ∈ b.1) : h (G i) < t := (hD' (G i)).1 t (hbZ ht)
  have habs {i t} (ht : t ∈ b.1) (hlt : t < h (G i)) : False := hlt.not_gt (above i t ht)
  apply hno
  refine ⟨h ∘ G, b.1, hmono.comp hG, by rw [← hZG 0]; exact hZcard _, above, fun a ha c hc d hd hac hcd => ?_⟩
  simp only [mem_union, mem_range, Function.comp, Finset.mem_coe] at ha hc hd
  rcases hd with ⟨k, rfl⟩ | hd <;> rcases hc with ⟨j, rfl⟩ | hc
  · rcases ha with ⟨i, rfl⟩ | ha
    · exact hred i j k ((hmono.comp hG).lt_iff_lt.mp hac) ((hmono.comp hG).lt_iff_lt.mp hcd)
    · exact (habs ha hac).elim
  · exact (habs hc hcd).elim
  · rcases ha with ⟨i, rfl⟩ | ha
    · exact (later (G i) (G j) (hG ((hmono.comp hG).lt_iff_lt.mp hac))).2 d (by rw [hZG]; exact hd)
    · exact (habs ha hac).elim
  · rcases ha with ⟨i, rfl⟩ | ha
    · exact (hD' (G i)).2 c (hbZ hc) d (hbZ hd) hcd
    · exact hZred a (hbZ ha) c (hbZ hc) d (hbZ hd) hac hcd

lemma tri_of_sorted (P : ℝ → ℝ → ℝ → Prop)
    (hP : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → (P x y z ↔ P y x z) ∧ (P x y z ↔ P x z y))
    (S : Set ℝ) (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → P a b c) :
    S.Triplewise P := by
  intro x hx y hy z hz hxy hyz hxz
  wlog hyz' : y < z generalizing y z
  · rw [(hP x y z hxy hyz hxz).2]
    exact this hz hy hxz hyz.symm hxy (lt_of_le_of_ne (not_lt.mp hyz') hyz.symm)
  rcases lt_or_gt_of_ne hxy with hxy' | hxy'
  · exact h x hx y hy z hz hxy' hyz'
  · rcases lt_or_gt_of_ne hxz with hxz' | hxz'
    · rw [(hP x y z hxy hyz hxz).1]; exact h y hy x hx z hz hxy' hxz'
    · rw [(hP x y z hxy hyz hxz).1, (hP y x z hxy.symm hxz hyz).2]
      exact h y hy z hz x hx hyz' hxz'

theorem erdos_rado_real (n : ℕ) (isRed : ℝ → ℝ → ℝ → Prop)
    (hSym : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (isRed x y z ↔ isRed y x z) ∧ (isRed x y z ↔ isRed x z y)) :
    (∃ e : (Ordinal.omega0 + (n : Ordinal.{0})).ToType ↪o ℝ, (Set.range e).Triplewise isRed) ∨
    (∃ s : Set ℝ, #s = 4 ∧ s.Triplewise (fun x y z ↦ ¬ isRed x y z)) := by
  classical
  by_cases hblue : ∃ s : Set ℝ, #s = 4 ∧ s.Triplewise (fun x y z ↦ ¬ isRed x y z)
  · exact Or.inr hblue
  left
  have hK : K4free isRed := fun a b c d hab hbc hcd => by
    by_contra! hcon
    obtain ⟨h1, h2, h3, h4⟩ := hcon
    apply hblue
    refine ⟨↑({a, b, c, d} : Finset ℝ), ?_, ?_⟩
    · have hc : ({a, b, c, d} : Finset ℝ).card = 4 := by
        simp [hab.ne, (hab.trans hbc).ne, (hab.trans hbc |>.trans hcd).ne,
          hbc.ne, (hbc.trans hcd).ne, hcd.ne]
      have hmk := Cardinal.mk_coe_finset (s := ({a, b, c, d} : Finset ℝ))
      rw [hc] at hmk; exact_mod_cast hmk
    · refine tri_of_sorted _ (fun x y z hxy hyz hxz =>
        ⟨not_congr (hSym x y z hxy hyz hxz).1, not_congr (hSym x y z hxy hyz hxz).2⟩) _ ?_
      intro u hu v hv w hw huv hvw
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu hv hw
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl | rfl <;> first | assumption | (exfalso; linarith)
  obtain ⟨x, T, hx, hTc, hxT, hred⟩ := main hK n
  obtain ⟨e, he⟩ := exists_embed n x (fun i => T.orderEmbOfFin hTc i) hx
    (T.orderEmbOfFin hTc).strictMono (fun i j => hxT i _ (T.orderEmbOfFin_mem hTc j))
  refine ⟨e, ?_⟩
  rw [he, Finset.range_orderEmbOfFin]
  exact tri_of_sorted _ hSym _ hred

end E70

theorem OMA.solution : type_of% @Erdos70.erdos_70.variants.erdos_rado := by
  intro n _ isRed hSym
  exact E70.erdos_rado_real n isRed hSym
