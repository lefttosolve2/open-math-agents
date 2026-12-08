import OMAStatements.S_mo_467765

namespace Src.S_mo_467765

def IsDiscreteFamily {X : Type*} [TopologicalSpace X] (A : Set (Set X)) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    Set.Subsingleton {V : Set X | V ∈ A ∧ (V ∩ U).Nonempty}

def HasCountablePartition {α : Type*} (s : Set α) (P : Set α → Prop) : Prop :=
  ∃ D : Partition s, Set.Countable D.parts ∧ ∀ A ∈ D.parts, P A

def Claim : Prop :=
    ∃ (X : Type*) (t : TopologicalSpace X),
      letI : TopologicalSpace X := t
      T2Space X ∧
        (∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
          HasCountablePartition B (fun A => LocallyFinite (fun U : ↥A => U.val))) ∧
        ¬ (∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
          HasCountablePartition B IsDiscreteFamily)

end Src.S_mo_467765

open Set Filter Topology

noncomputable section

namespace BingH

abbrev OPair := {p : ℝ × ℝ // p.1 ≠ p.2}
abbrev UPair := {p : ℝ × ℝ // p.1 < p.2}

inductive X : Type
  | main (r : ℝ)
  | conf (p : UPair)
  | iso (q : OPair) (i : ℕ)

def C (q : OPair) : Set X := Set.range (X.iso q)

def rho (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

def Nb (r : ℝ) (n : ℕ) : Set X :=
  {x | x = X.main r ∨ ∃ q : OPair, x ∈ C q ∧ q.1.1 = r ∧ |r - q.1.2| < rho n}

def Mb (p : UPair) (k : ℕ) : Set X :=
  {x | x = X.conf p ∨ ∃ q : OPair,
      (q.1 = (p.1.1, p.1.2) ∨ q.1 = (p.1.2, p.1.1)) ∧
      ∃ j : ℕ, k ≤ j ∧ x = X.iso q j}

inductive Gen : Type
  | N (r : ℝ) (n : ℕ)
  | S (q : OPair) (i : ℕ)
  | M (p : UPair) (j : ℕ)

def Gen.set : Gen → Set X
  | .N r n => Nb r n
  | .S q i => {X.iso q i}
  | .M p j => Mb p j

def B0 : Set (Set X) := Set.range Gen.set

instance : TopologicalSpace X := TopologicalSpace.generateFrom B0

end BingH

namespace BingH

@[simp] lemma mem_Nb {x : X} {r : ℝ} {n : ℕ} :
    x ∈ Nb r n ↔ x = X.main r ∨ ∃ q : OPair, x ∈ C q ∧ q.1.1 = r ∧ |r - q.1.2| < rho n := Iff.rfl

@[simp] lemma mem_Mb {x : X} {p : UPair} {k : ℕ} :
    x ∈ Mb p k ↔ x = X.conf p ∨ ∃ q : OPair,
      (q.1 = (p.1.1, p.1.2) ∨ q.1 = (p.1.2, p.1.1)) ∧
      ∃ j : ℕ, k ≤ j ∧ x = X.iso q j := Iff.rfl

lemma mem_C {x : X} {q : OPair} : x ∈ C q ↔ ∃ i : ℕ, x = X.iso q i := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩

lemma rho_pos (n : ℕ) : 0 < rho n := by
  have h : (0:ℝ) < (n:ℝ)+1 := by exact_mod_cast Nat.succ_pos n
  exact inv_pos.mpr h

lemma rho_antitone {m n : ℕ} (h : m ≤ n) : rho n ≤ rho m := by
  have hm : (0:ℝ) < (m:ℝ)+1 := by exact_mod_cast Nat.succ_pos m
  have hn : (0:ℝ) < (n:ℝ)+1 := by exact_mod_cast Nat.succ_pos n
  apply (inv_le_inv₀ hn hm).2
  exact_mod_cast Nat.add_le_add_right h 1

lemma exists_rho_lt {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, rho n < ε := by
  simpa [rho, one_div] using exists_nat_one_div_lt h

end BingH

namespace BingH

lemma gen_set_mem_main {g : Gen} {r : ℝ} :
    X.main r ∈ g.set → ∃ n : ℕ, g.set = Nb r n := by
  cases g with
  | N r' n =>
      intro h
      rw [Gen.set, mem_Nb] at h
      rcases h with h | ⟨q, hq, -, -⟩
      · injection h with hr
        subst hr
        exact ⟨n, rfl⟩
      · rw [mem_C] at hq
        rcases hq with ⟨i, hi⟩
        cases hi
  | S q i =>
      intro h
      have h' : X.main r = X.iso q i := by simpa [Gen.set] using h
      cases h'
  | M p j =>
      intro h
      rw [Gen.set, mem_Mb] at h
      rcases h with h | ⟨q, -, i, -, hi⟩
      · cases h
      · cases hi

lemma gen_set_mem_conf {g : Gen} {p : UPair} :
    X.conf p ∈ g.set → ∃ k : ℕ, g.set = Mb p k := by
  cases g with
  | N r n =>
      intro h
      rw [Gen.set, mem_Nb] at h
      rcases h with h | ⟨q, hq, -, -⟩
      · cases h
      · rw [mem_C] at hq
        rcases hq with ⟨i, hi⟩
        cases hi
  | S q i =>
      intro h
      have h' : X.conf p = X.iso q i := by simpa [Gen.set] using h
      cases h'
  | M p' j =>
      intro h
      rw [Gen.set, mem_Mb] at h
      rcases h with h | ⟨q, -, i, -, hi⟩
      · injection h with hp
        subst hp
        exact ⟨j, rfl⟩
      · cases hi

end BingH

namespace BingH

lemma nb_mono {r : ℝ} {m n : ℕ} (h : m ≤ n) : Nb r n ⊆ Nb r m := by
  intro x hx
  rw [mem_Nb] at hx ⊢
  rcases hx with hx | ⟨q, hq, hq1, hq2⟩
  · exact Or.inl hx
  · exact Or.inr ⟨q, hq, hq1, lt_of_lt_of_le hq2 (rho_antitone h)⟩

lemma mb_mono {p : UPair} {k l : ℕ} (h : k ≤ l) : Mb p l ⊆ Mb p k := by
  intro x hx
  rw [mem_Mb] at hx ⊢
  rcases hx with hx | ⟨q, hq, j, hj, hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨q, hq, j, le_trans h hj, hx⟩

theorem hb0 : TopologicalSpace.IsTopologicalBasis B0 := by
  refine ⟨?_, ?_, rfl⟩
  · intro t1 ht1 t2 ht2 x hx
    rcases ht1 with ⟨g1, rfl⟩
    rcases ht2 with ⟨g2, rfl⟩
    cases x with
    | iso q i =>
        refine ⟨{X.iso q i}, ⟨Gen.S q i, rfl⟩, by simp, ?_⟩
        intro y hy
        have hy' : y = X.iso q i := by simpa using hy
        subst hy'
        exact hx
    | main r =>
        obtain ⟨n1, hn1⟩ := gen_set_mem_main hx.1
        obtain ⟨n2, hn2⟩ := gen_set_mem_main hx.2
        refine ⟨Nb r (max n1 n2), ⟨Gen.N r (max n1 n2), rfl⟩, ?_, ?_⟩
        · simp
        · intro y hy
          constructor
          · rw [hn1]
            exact nb_mono (le_max_left n1 n2) hy
          · rw [hn2]
            exact nb_mono (le_max_right n1 n2) hy
    | conf p =>
        obtain ⟨k1, hk1⟩ := gen_set_mem_conf hx.1
        obtain ⟨k2, hk2⟩ := gen_set_mem_conf hx.2
        refine ⟨Mb p (max k1 k2), ⟨Gen.M p (max k1 k2), rfl⟩, ?_, ?_⟩
        · simp
        · intro y hy
          constructor
          · rw [hk1]
            exact mb_mono (le_max_left k1 k2) hy
          · rw [hk2]
            exact mb_mono (le_max_right k1 k2) hy
  · apply Set.eq_univ_of_forall
    intro x
    cases x with
    | main r => exact ⟨Nb r 0, ⟨Gen.N r 0, rfl⟩, by simp⟩
    | conf p => exact ⟨Mb p 0, ⟨Gen.M p 0, rfl⟩, by simp⟩
    | iso q i => exact ⟨{X.iso q i}, ⟨Gen.S q i, rfl⟩, by simp⟩

end BingH

namespace BingH

lemma disjoint_Nb_of_ne {r s : ℝ} {n m : ℕ} (h : r ≠ s) :
    Disjoint (Nb r n) (Nb s m) := by
  apply Set.disjoint_left.2
  intro x hx1 hx2
  cases x with
  | main r' =>
      rw [mem_Nb] at hx1 hx2
      rcases hx1 with h1 | ⟨q1, hq1, -, -⟩
      · rcases hx2 with h2 | ⟨q2, hq2, -, -⟩
        · injection h1 with h1'
          injection h2 with h2'
          exact h (h1'.symm.trans h2')
        · rw [mem_C] at hq2
          rcases hq2 with ⟨i, hi⟩
          cases hi
      · rw [mem_C] at hq1
        rcases hq1 with ⟨i, hi⟩
        cases hi
  | conf p =>
      rw [mem_Nb] at hx1
      rcases hx1 with h1 | ⟨q1, hq1, -, -⟩
      · cases h1
      · rw [mem_C] at hq1
        rcases hq1 with ⟨i, hi⟩
        cases hi
  | iso q i =>
      rw [mem_Nb] at hx1 hx2
      rcases hx1 with h1 | ⟨q1, hq1, hq1r, -⟩
      · cases h1
      · rcases hx2 with h2 | ⟨q2, hq2, hq2s, -⟩
        · cases h2
        · rw [mem_C] at hq1 hq2
          rcases hq1 with ⟨j1, hj1⟩
          rcases hq2 with ⟨j2, hj2⟩
          injection hj1 with hq1' hi1
          injection hj2 with hq2' hi2
          have hqq : q1 = q2 := hq1'.symm.trans hq2'
          exact h (hq1r.symm.trans ((congrArg (fun p : OPair => p.1.1) hqq).trans hq2s))

end BingH

namespace BingH

lemma upair_eq_of_pair_eq {p q : UPair} {a b : ℝ}
    (hp : (a, b) = (p.1.1, p.1.2) ∨ (a, b) = (p.1.2, p.1.1))
    (hq : (a, b) = (q.1.1, q.1.2) ∨ (a, b) = (q.1.2, q.1.1)) : p = q := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · apply Subtype.ext
    apply Prod.ext
    · exact (Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hq).1
    · exact (Prod.mk.inj hp).2.symm.trans (Prod.mk.inj hq).2
  · have h1 := (Prod.mk.inj hp).1
    have h2 := (Prod.mk.inj hp).2
    have h3 := (Prod.mk.inj hq).1
    have h4 := (Prod.mk.inj hq).2
    exfalso
    have hlt := p.2
    have hlt' := q.2
    linarith
  · have h1 := (Prod.mk.inj hp).1
    have h2 := (Prod.mk.inj hp).2
    have h3 := (Prod.mk.inj hq).1
    have h4 := (Prod.mk.inj hq).2
    exfalso
    have hlt := p.2
    have hlt' := q.2
    linarith
  · apply Subtype.ext
    apply Prod.ext
    · exact (Prod.mk.inj hp).2.symm.trans (Prod.mk.inj hq).2
    · exact (Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hq).1

lemma disjoint_Mb_of_ne {p q : UPair} {k l : ℕ} (h : p ≠ q) :
    Disjoint (Mb p k) (Mb q l) := by
  apply Set.disjoint_left.2
  intro x hx1 hx2
  cases x with
  | main r =>
      rw [mem_Mb] at hx1
      rcases hx1 with h1 | ⟨q1, -, j, -, hj⟩
      · cases h1
      · cases hj
  | conf p' =>
      rw [mem_Mb] at hx1 hx2
      rcases hx1 with h1 | ⟨q1, -, j, -, hj⟩
      · rcases hx2 with h2 | ⟨q2, -, j2, -, hj2⟩
        · injection h1 with h1'
          injection h2 with h2'
          exact h (h1'.symm.trans h2')
        · cases hj2
      · cases hj
  | iso q' i =>
      rw [mem_Mb] at hx1 hx2
      rcases hx1 with h1 | ⟨q1, hq1, j1, -, hj1⟩
      · cases h1
      · rcases hx2 with h2 | ⟨q2, hq2, j2, -, hj2⟩
        · cases h2
        · injection hj1 with hq1' hi1
          injection hj2 with hq2' hi2
          have hqq : q1 = q2 := hq1'.symm.trans hq2'
          apply h
          apply upair_eq_of_pair_eq (a := q1.1.1) (b := q1.1.2)
          · exact hq1
          · rw [hqq]
            exact hq2

end BingH

namespace BingH

lemma disjoint_Nb_Mb {r : ℝ} {p : UPair} {n k : ℕ}
    (h : (r = p.1.1 ∨ r = p.1.2) → rho n < |p.1.1 - p.1.2|) :
    Disjoint (Nb r n) (Mb p k) := by
  apply Set.disjoint_left.2
  intro x hx1 hx2
  cases x with
  | main r' =>
      rw [mem_Mb] at hx2
      rcases hx2 with h2 | ⟨q2, -, j, -, hj⟩
      · cases h2
      · cases hj
  | conf p' =>
      rw [mem_Nb] at hx1
      rcases hx1 with h1 | ⟨q1, hq1, -, -⟩
      · cases h1
      · rw [mem_C] at hq1
        rcases hq1 with ⟨i, hi⟩
        cases hi
  | iso q i =>
      rw [mem_Nb] at hx1
      rw [mem_Mb] at hx2
      rcases hx1 with h1 | ⟨q1, hq1, hq1r, hq1d⟩
      · cases h1
      · rcases hx2 with h2 | ⟨q2, hq2, j, -, hj⟩
        · cases h2
        · injection hj with hq2' hi
          have hqq : q1 = q2 := by
            rw [mem_C] at hq1
            rcases hq1 with ⟨j1, hj1⟩
            injection hj1 with hq1' hi1
            exact hq1'.symm.trans hq2'
          -- q1 is one of p's ordered pairs and has first component r
          have hpair : (q1.1 = (p.1.1, p.1.2) ∨ q1.1 = (p.1.2, p.1.1)) := by
            rw [hqq]
            exact hq2
          have hend : r = p.1.1 ∨ r = p.1.2 := by
            rcases hpair with hp | hp
            · left
              have := congrArg Prod.fst hp
              simp at this
              exact hq1r.symm.trans this
            · right
              have := congrArg Prod.fst hp
              simp at this
              exact hq1r.symm.trans this
          have hdist : |r - q1.1.2| = |p.1.1 - p.1.2| := by
            rcases hpair with hp | hp
            · have h1 := congrArg Prod.fst hp
              have h2 := congrArg Prod.snd hp
              simp at h1 h2
              rw [← hq1r, h1, h2]
            · have h1 := congrArg Prod.fst hp
              have h2 := congrArg Prod.snd hp
              simp at h1 h2
              rw [← hq1r, h1, h2, abs_sub_comm]
          exact not_lt_of_ge (le_of_lt (h hend) |>.trans_eq hdist.symm) hq1d

end BingH

namespace BingH

lemma exists_disjoint_singleton_Nb {q : OPair} {i : ℕ} {r : ℝ} :
    ∃ n : ℕ, Disjoint {X.iso q i} (Nb r n) := by
  by_cases hq : q.1.1 = r
  · have hd : 0 < |r - q.1.2| := by
      apply abs_pos.2
      intro h
      apply q.2
      exact hq.trans (sub_eq_zero.1 h)
    obtain ⟨n, hn⟩ := exists_rho_lt hd
    refine ⟨n, Set.disjoint_left.2 ?_⟩
    intro x hx1 hx2
    have hx : x = X.iso q i := by simpa using hx1
    subst hx
    rw [mem_Nb] at hx2
    rcases hx2 with h2 | ⟨q', hq', hq'r, hq'd⟩
    · cases h2
    · rw [mem_C] at hq'
      rcases hq' with ⟨j, hj⟩
      injection hj with hqq hi
      have : |r - q.1.2| < rho n := by
        have := congrArg (fun p : OPair => p.1.2) hqq.symm
        simp at this
        rwa [this] at hq'd
      exact not_lt_of_ge (le_of_lt hn) this
  · refine ⟨0, Set.disjoint_left.2 ?_⟩
    intro x hx1 hx2
    have hx : x = X.iso q i := by simpa using hx1
    subst hx
    rw [mem_Nb] at hx2
    rcases hx2 with h2 | ⟨q', hq', hq'r, -⟩
    · cases h2
    · rw [mem_C] at hq'
      rcases hq' with ⟨j, hj⟩
      injection hj with hqq hi
      apply hq
      have := congrArg (fun p : OPair => p.1.1) hqq.symm
      simp at this
      exact this.symm.trans hq'r

lemma exists_disjoint_singleton_Mb {q : OPair} {i : ℕ} {p : UPair} :
    ∃ k : ℕ, Disjoint {X.iso q i} (Mb p k) := by
  refine ⟨i + 1, Set.disjoint_left.2 ?_⟩
  intro x hx1 hx2
  have hx : x = X.iso q i := by simpa using hx1
  subst hx
  rw [mem_Mb] at hx2
  rcases hx2 with h2 | ⟨q', -, j, hj, hx2⟩
  · cases h2
  · injection hx2 with hqq hi
    omega

end BingH

namespace BingH

theorem t2 : T2Space X := by
  refine ⟨?_⟩
  intro x y hne
  cases x with
  | main r =>
      cases y with
      | main s =>
          have hrs : r ≠ s := by
            intro h
            apply hne
            cases h
            rfl
          exact ⟨Nb r 0, Nb s 0, hb0.isOpen ⟨Gen.N r 0, rfl⟩, hb0.isOpen ⟨Gen.N s 0, rfl⟩,
            by simp, by simp, disjoint_Nb_of_ne hrs⟩
      | conf p =>
          have hdist : 0 < |p.1.1 - p.1.2| := abs_pos.2 (sub_ne_zero.2 (ne_of_lt p.2))
          by_cases hend : r = p.1.1 ∨ r = p.1.2
          · obtain ⟨n, hn⟩ := exists_rho_lt hdist
            exact ⟨Nb r n, Mb p 0, hb0.isOpen ⟨Gen.N r n, rfl⟩, hb0.isOpen ⟨Gen.M p 0, rfl⟩,
              by simp, by simp, disjoint_Nb_Mb (fun _ => hn)⟩
          · exact ⟨Nb r 0, Mb p 0, hb0.isOpen ⟨Gen.N r 0, rfl⟩, hb0.isOpen ⟨Gen.M p 0, rfl⟩,
              by simp, by simp, disjoint_Nb_Mb (fun h => absurd h hend)⟩
      | iso q i =>
          obtain ⟨n, hn⟩ := exists_disjoint_singleton_Nb (q := q) (i := i) (r := r)
          exact ⟨Nb r n, {X.iso q i}, hb0.isOpen ⟨Gen.N r n, rfl⟩, hb0.isOpen ⟨Gen.S q i, rfl⟩,
            by simp, by simp, hn.symm⟩
  | conf p =>
      cases y with
      | main r =>
          have hdist : 0 < |p.1.1 - p.1.2| := abs_pos.2 (sub_ne_zero.2 (ne_of_lt p.2))
          by_cases hend : r = p.1.1 ∨ r = p.1.2
          · obtain ⟨n, hn⟩ := exists_rho_lt hdist
            exact ⟨Mb p 0, Nb r n, hb0.isOpen ⟨Gen.M p 0, rfl⟩, hb0.isOpen ⟨Gen.N r n, rfl⟩,
              by simp, by simp, (disjoint_Nb_Mb (fun _ => hn)).symm⟩
          · exact ⟨Mb p 0, Nb r 0, hb0.isOpen ⟨Gen.M p 0, rfl⟩, hb0.isOpen ⟨Gen.N r 0, rfl⟩,
              by simp, by simp, (disjoint_Nb_Mb (fun h => absurd h hend)).symm⟩
      | conf q =>
          have hpq : p ≠ q := by
            intro h
            apply hne
            cases h
            rfl
          exact ⟨Mb p 0, Mb q 0, hb0.isOpen ⟨Gen.M p 0, rfl⟩, hb0.isOpen ⟨Gen.M q 0, rfl⟩,
            by simp, by simp, disjoint_Mb_of_ne hpq⟩
      | iso q i =>
          obtain ⟨k, hk⟩ := exists_disjoint_singleton_Mb (q := q) (i := i) (p := p)
          exact ⟨Mb p k, {X.iso q i}, hb0.isOpen ⟨Gen.M p k, rfl⟩, hb0.isOpen ⟨Gen.S q i, rfl⟩,
            by simp, by simp, hk.symm⟩
  | iso q i =>
      cases y with
      | main r =>
          obtain ⟨n, hn⟩ := exists_disjoint_singleton_Nb (q := q) (i := i) (r := r)
          exact ⟨{X.iso q i}, Nb r n, hb0.isOpen ⟨Gen.S q i, rfl⟩, hb0.isOpen ⟨Gen.N r n, rfl⟩,
            by simp, by simp, hn⟩
      | conf p =>
          obtain ⟨k, hk⟩ := exists_disjoint_singleton_Mb (q := q) (i := i) (p := p)
          exact ⟨{X.iso q i}, Mb p k, hb0.isOpen ⟨Gen.S q i, rfl⟩, hb0.isOpen ⟨Gen.M p k, rfl⟩,
            by simp, by simp, hk⟩
      | iso q' i' =>
          exact ⟨{X.iso q i}, {X.iso q' i'}, hb0.isOpen ⟨Gen.S q i, rfl⟩, hb0.isOpen ⟨Gen.S q' i', rfl⟩,
            by simp, by simp, Set.disjoint_left.2 (fun z hz hz' => hne (by simpa using hz.symm.trans hz'))⟩

end BingH

namespace BingH

def SLayer (n i : ℕ) : Set (Set X) :=
  {U | ∃ q : OPair, rho n < |q.1.1 - q.1.2| ∧ U = {X.iso q i}}

def MLayer (n j : ℕ) : Set (Set X) :=
  {U | ∃ p : UPair, rho n < |p.1.1 - p.1.2| ∧ U = Mb p j}

def NLayer (n : ℕ) : Set (Set X) := Set.range (fun r => Nb r n)

lemma finite_meeting_singleton {A : Set (Set X)} (hA : ∀ U ∈ A, ∃ y : X, U = {y}) (x : X) :
    {U : ↥A | (U.val ∩ {x}).Nonempty}.Finite := by
  apply Set.Subsingleton.finite
  intro U hU V hV
  apply Subtype.ext
  have hU' : (U.val ∩ {x}).Nonempty := hU
  have hV' : (V.val ∩ {x}).Nonempty := hV
  obtain ⟨y, hyU, hyx⟩ := hU'
  obtain ⟨z, hzV, hzx⟩ := hV'
  have hy : y = x := by simpa using hyx
  have hz : z = x := by simpa using hzx
  obtain ⟨y0, hy0⟩ := hA U.val U.property
  obtain ⟨z0, hz0⟩ := hA V.val V.property
  have hUeq : U.val = {x} := by
    rw [hy0] at hyU ⊢
    have hyy : y = y0 := by simpa using hyU
    rw [← hyy, hy]
  have hVeq : V.val = {x} := by
    rw [hz0] at hzV ⊢
    have hzz : z = z0 := by simpa using hzV
    rw [← hzz, hz]
  rw [hUeq, hVeq]

lemma locallyFinite_SLayer (n i : ℕ) :
    LocallyFinite (fun U : ↥(SLayer n i) => U.val) := by
  intro x
  cases x with
  | main r =>
      refine ⟨Nb r n, hb0.mem_nhds ⟨Gen.N r n, rfl⟩ (by simp), ?_⟩
      have hempty : {U : ↥(SLayer n i) | (U.val ∩ Nb r n).Nonempty} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro U hU
        obtain ⟨y, hyU, hyN⟩ := hU
        rcases U with ⟨U, hU'⟩
        rcases hU' with ⟨q, hq, rfl⟩
        have hy : y = X.iso q i := by simpa using hyU
        subst hy
        rw [mem_Nb] at hyN
        rcases hyN with h' | ⟨q', hq', hq'r, hq'd⟩
        · cases h'
        · rw [mem_C] at hq'
          rcases hq' with ⟨j, hj⟩
          injection hj with hqq hi
          rw [← hqq] at hq'r hq'd
          have hd : |r - q.1.2| = |q.1.1 - q.1.2| := by rw [← hq'r]
          exact not_lt_of_ge (le_of_lt hq) (hd ▸ hq'd)
      rw [hempty]
      exact Set.finite_empty
  | conf p =>
      refine ⟨Mb p (i + 1), hb0.mem_nhds ⟨Gen.M p (i + 1), rfl⟩ (by simp), ?_⟩
      have hempty : {U : ↥(SLayer n i) | (U.val ∩ Mb p (i + 1)).Nonempty} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro U hU
        obtain ⟨y, hyU, hyM⟩ := hU
        rcases U with ⟨U, hU'⟩
        rcases hU' with ⟨q, hq, rfl⟩
        have hy : y = X.iso q i := by simpa using hyU
        subst hy
        rw [mem_Mb] at hyM
        rcases hyM with h' | ⟨q', -, j, hj, hx⟩
        · cases h'
        · injection hx with hqq hi
          omega
      rw [hempty]
      exact Set.finite_empty
  | iso q' i' =>
      refine ⟨{X.iso q' i'}, hb0.mem_nhds ⟨Gen.S q' i', rfl⟩ (by simp), ?_⟩
      exact finite_meeting_singleton (fun U hU => by
        rcases hU with ⟨q, -, rfl⟩
        exact ⟨X.iso q i, rfl⟩) _

end BingH

namespace BingH

lemma locallyFinite_MLayer (n j : ℕ) :
    LocallyFinite (fun U : ↥(MLayer n j) => U.val) := by
  intro x
  cases x with
  | main r =>
      refine ⟨Nb r n, hb0.mem_nhds ⟨Gen.N r n, rfl⟩ (by simp), ?_⟩
      have hempty : {U : ↥(MLayer n j) | (U.val ∩ Nb r n).Nonempty} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro U hU
        obtain ⟨y, hyU, hyN⟩ := hU
        rcases U with ⟨U, hU'⟩
        rcases hU' with ⟨p, hp, rfl⟩
        exact Set.disjoint_left.1 (disjoint_Nb_Mb (fun _ => hp)) hyN hyU
      rw [hempty]
      exact Set.finite_empty
  | conf p' =>
      refine ⟨Mb p' (j + 1), hb0.mem_nhds ⟨Gen.M p' (j + 1), rfl⟩ (by simp), ?_⟩
      apply Set.Subsingleton.finite
      intro U hU V hV
      apply Subtype.ext
      rcases U with ⟨U, hU'⟩
      rcases hU' with ⟨p, hp, rfl⟩
      rcases V with ⟨V, hV'⟩
      rcases hV' with ⟨q, hq, rfl⟩
      have hpp' : p = p' := by
        by_contra hne
        obtain ⟨y, hyU, hyN⟩ := hU
        exact Set.disjoint_left.1 (disjoint_Mb_of_ne hne) hyU hyN
      have hqp' : q = p' := by
        by_contra hne
        obtain ⟨y, hyV, hyN⟩ := hV
        exact Set.disjoint_left.1 (disjoint_Mb_of_ne hne) hyV hyN
      simp [hpp', hqp']
  | iso q' i' =>
      refine ⟨{X.iso q' i'}, hb0.mem_nhds ⟨Gen.S q' i', rfl⟩ (by simp), ?_⟩
      apply Set.Subsingleton.finite
      intro U hU V hV
      apply Subtype.ext
      rcases U with ⟨U, hU'⟩
      rcases hU' with ⟨p, hp, rfl⟩
      rcases V with ⟨V, hV'⟩
      rcases hV' with ⟨q, hq, rfl⟩
      have hxU : X.iso q' i' ∈ Mb p j := by
        obtain ⟨y, hyU, hyx⟩ := hU
        have hy : y = X.iso q' i' := by simpa using hyx
        rwa [← hy]
      have hxV : X.iso q' i' ∈ Mb q j := by
        obtain ⟨y, hyV, hyx⟩ := hV
        have hy : y = X.iso q' i' := by simpa using hyx
        rwa [← hy]
      rw [mem_Mb] at hxU hxV
      rcases hxU with hU' | ⟨q1, hq1, j1, -, hj1⟩
      · cases hU'
      · rcases hxV with hV' | ⟨q2, hq2, j2, -, hj2⟩
        · cases hV'
        · injection hj1 with hq1' hi1
          injection hj2 with hq2' hi2
          have hqq : q1 = q2 := hq1'.symm.trans hq2'
          have hpq : p = q := by
            apply upair_eq_of_pair_eq (a := q1.1.1) (b := q1.1.2)
            · exact hq1
            · rw [hqq]
              exact hq2
          simp [hpq]

end BingH

namespace BingH

lemma locallyFinite_NLayer (n : ℕ) :
    LocallyFinite (fun U : ↥(NLayer n) => U.val) := by
  intro x
  cases x with
  | main r' =>
      refine ⟨Nb r' 0, hb0.mem_nhds ⟨Gen.N r' 0, rfl⟩ (by simp), ?_⟩
      apply Set.Subsingleton.finite
      intro U hU V hV
      apply Subtype.ext
      rcases U with ⟨U, ⟨r, rfl⟩⟩
      rcases V with ⟨V, ⟨s, rfl⟩⟩
      have hrr' : r = r' := by
        by_contra hne
        obtain ⟨y, hyU, hyN⟩ := hU
        exact Set.disjoint_left.1 (disjoint_Nb_of_ne hne) hyU hyN
      have hsr' : s = r' := by
        by_contra hne
        obtain ⟨y, hyV, hyN⟩ := hV
        exact Set.disjoint_left.1 (disjoint_Nb_of_ne hne) hyV hyN
      simp [hrr', hsr']
  | conf p' =>
      refine ⟨Mb p' 0, hb0.mem_nhds ⟨Gen.M p' 0, rfl⟩ (by simp), ?_⟩
      let U1 : ↥(NLayer n) := ⟨Nb p'.1.1 n, ⟨p'.1.1, rfl⟩⟩
      let U2 : ↥(NLayer n) := ⟨Nb p'.1.2 n, ⟨p'.1.2, rfl⟩⟩
      apply Set.Finite.subset ((Set.finite_singleton U2).insert U1)
      intro U hU
      rcases U with ⟨U, ⟨r, rfl⟩⟩
      have hend : r = p'.1.1 ∨ r = p'.1.2 := by
        by_contra hno
        push_neg at hno
        obtain ⟨y, hyU, hyN⟩ := hU
        exact Set.disjoint_left.1 (disjoint_Nb_Mb (fun h => absurd h (by simp [hno.1, hno.2]))) hyU hyN
      rcases hend with h | h
      · apply Set.mem_insert_iff.2
        left
        apply Subtype.ext
        simp [U1, h]
      · apply Set.mem_insert_iff.2
        right
        apply Set.mem_singleton_iff.2
        apply Subtype.ext
        simp [U2, h]
  | iso q' i' =>
      refine ⟨{X.iso q' i'}, hb0.mem_nhds ⟨Gen.S q' i', rfl⟩ (by simp), ?_⟩
      apply Set.Subsingleton.finite
      intro U hU V hV
      apply Subtype.ext
      rcases U with ⟨U, ⟨r, rfl⟩⟩
      rcases V with ⟨V, ⟨s, rfl⟩⟩
      have hxU : X.iso q' i' ∈ Nb r n := by
        obtain ⟨y, hyU, hyx⟩ := hU
        have hy : y = X.iso q' i' := by simpa using hyx
        rwa [← hy]
      have hxV : X.iso q' i' ∈ Nb s n := by
        obtain ⟨y, hyV, hyx⟩ := hV
        have hy : y = X.iso q' i' := by simpa using hyx
        rwa [← hy]
      rw [mem_Nb] at hxU hxV
      rcases hxU with hU' | ⟨q1, hq1, hq1r, -⟩
      · cases hU'
      · rcases hxV with hV' | ⟨q2, hq2, hq2s, -⟩
        · cases hV'
        · rw [mem_C] at hq1 hq2
          rcases hq1 with ⟨j1, hj1⟩
          rcases hq2 with ⟨j2, hj2⟩
          injection hj1 with hq1' hi1
          injection hj2 with hq2' hi2
          have hqq : q1 = q2 := hq1'.symm.trans hq2'
          have hrs : r = s := hq1r.symm.trans ((congrArg (fun p : OPair => p.1.1) hqq).trans hq2s)
          simp [hrs]

end BingH

namespace BingH

lemma locallyFinite_subset {A B : Set (Set X)}
    (hB : LocallyFinite (fun U : ↥B => U.val)) (hAB : A ⊆ B) :
    LocallyFinite (fun U : ↥A => U.val) := by
  intro x
  obtain ⟨t, ht, hfin⟩ := hB x
  refine ⟨t, ht, ?_⟩
  let f : ↥A ↪ ↥B := ⟨fun U => ⟨U.val, hAB U.property⟩, by
    intro U V h
    apply Subtype.ext
    dsimp at h
    exact congrArg (Subtype.val : ↥B → Set X) h⟩
  have hset : {U : ↥A | (U.val ∩ t).Nonempty} = f ⁻¹' {U : ↥B | (U.val ∩ t).Nonempty} := rfl
  rw [hset]
  exact hfin.preimage_embedding f

abbrev I : Type := ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)

def layer : I → Set (Set X)
  | Sum.inl n => NLayer n
  | Sum.inr (Sum.inl (n, i)) => SLayer n i
  | Sum.inr (Sum.inr (n, j)) => MLayer n j

lemma layer_LF (i : I) : LocallyFinite (fun U : ↥(layer i) => U.val) := by
  cases i with
  | inl n => exact locallyFinite_NLayer n
  | inr i =>
      cases i with
      | inl p => exact locallyFinite_SLayer p.1 p.2
      | inr p => exact locallyFinite_MLayer p.1 p.2

def chooseN (q : OPair) : ℕ :=
  Classical.choose (exists_rho_lt (abs_pos.2 (sub_ne_zero.2 q.2)))

lemma chooseN_spec (q : OPair) : rho (chooseN q) < |q.1.1 - q.1.2| :=
  Classical.choose_spec (exists_rho_lt (abs_pos.2 (sub_ne_zero.2 q.2)))

def chooseNp (p : UPair) : ℕ :=
  Classical.choose (exists_rho_lt (abs_pos.2 (sub_ne_zero.2 (ne_of_lt p.2))))

lemma chooseNp_spec (p : UPair) : rho (chooseNp p) < |p.1.1 - p.1.2| :=
  Classical.choose_spec (exists_rho_lt (abs_pos.2 (sub_ne_zero.2 (ne_of_lt p.2))))

def Gen.idx : Gen → I
  | .N _ n => Sum.inl n
  | .S q i => Sum.inr (Sum.inl (chooseN q, i))
  | .M p j => Sum.inr (Sum.inr (chooseNp p, j))

lemma Gen.set_mem_layer (g : Gen) : g.set ∈ layer g.idx := by
  cases g with
  | N r n => exact ⟨r, rfl⟩
  | S q i => exact ⟨q, chooseN_spec q, rfl⟩
  | M p j => exact ⟨p, chooseNp_spec p, rfl⟩

def gOf (B : ↥B0) : Gen := Classical.choose B.property

lemma gOf_spec (B : ↥B0) : (gOf B).set = B.val := Classical.choose_spec B.property

def fidx (B : ↥B0) : I := Gen.idx (gOf B)

def fiber (i : I) : Set (Set X) := {B | ∃ hB : B ∈ B0, fidx ⟨B, hB⟩ = i}

lemma fiber_subset_layer (i : I) : fiber i ⊆ layer i := by
  intro B hB
  rcases hB with ⟨hB0, hi⟩
  have hset := gOf_spec ⟨B, hB0⟩
  have := Gen.set_mem_layer (gOf ⟨B, hB0⟩)
  rw [hset] at this
  dsimp [fidx] at hi
  rw [hi] at this
  exact this

lemma fiber_inj {B : Set X} {i j : I} (hi : B ∈ fiber i) (hj : B ∈ fiber j) : i = j := by
  rcases hi with ⟨hiB, hi⟩
  rcases hj with ⟨hjB, hj⟩
  have : (⟨B, hiB⟩ : ↥B0) = ⟨B, hjB⟩ := rfl
  rw [this] at hi
  exact hi.symm.trans hj

lemma mem_fiber_self {B : Set X} (hB : B ∈ B0) : B ∈ fiber (fidx ⟨B, hB⟩) := ⟨hB, rfl⟩

end BingH

namespace BingH

theorem sigmaLF_partition :
    Src.S_mo_467765.HasCountablePartition B0
      (fun A => LocallyFinite (fun U : ↥A => U.val)) := by
  have hpd : (Set.range fiber).PairwiseDisjoint id := by
    intro U hU V hV hne
    rcases hU with ⟨i, rfl⟩
    rcases hV with ⟨j, rfl⟩
    apply Set.disjoint_left.2
    intro B hi hj
    apply hne
    exact congrArg fiber (fiber_inj hi hj)
  have hindep : sSupIndep (Set.range fiber) := hpd.sSupIndep
  have hsSup : sSup (Set.range fiber) = B0 := by
    rw [Set.sSup_eq_sUnion]
    ext B
    constructor
    · intro h
      rcases h with ⟨U, hU, hB⟩
      rcases hU with ⟨i, rfl⟩
      rcases hB with ⟨hB0, -⟩
      exact hB0
    · intro hB
      exact ⟨fiber (fidx ⟨B, hB⟩), ⟨fidx ⟨B, hB⟩, rfl⟩, mem_fiber_self hB⟩
  refine ⟨Partition.removeBot (Set.range fiber) hindep hsSup, ?_, ?_⟩
  · apply Set.Countable.mono (Set.diff_subset)
    exact Set.countable_range fiber
  · intro A hA
    rcases hA with ⟨⟨i, rfl⟩, -⟩
    exact locallyFinite_subset (layer_LF i) (fiber_subset_layer i)

end BingH

namespace BingH

lemma exists_close_pair {N : Set ℝ} (hN : ¬ N.Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ N, ∃ s ∈ N, r ≠ s ∧ |r - s| < δ := by
  classical
  by_contra h
  apply hN
  let f : ℝ → ℚ := fun r =>
    if hr : r ∈ N then
      Classical.choose (exists_rat_btwn (show r - δ / 2 < r + δ / 2 by linarith [half_pos hδ]))
    else 0
  have hf : ∀ r ∈ N, |(f r : ℝ) - r| < δ / 2 := by
    intro r hr
    dsimp [f]
    rw [if_pos hr]
    have hq := Classical.choose_spec (exists_rat_btwn (show r - δ / 2 < r + δ / 2 by linarith [half_pos hδ]))
    rw [abs_lt]
    constructor <;> linarith [hq.1, hq.2]
  apply countable_of_injective_of_countable_image (f := f)
  · intro r hr s hs hfs
    by_contra hrs
    apply h
    refine ⟨r, hr, s, hs, hrs, ?_⟩
    have h1 := hf r hr
    have h2 := hf s hs
    have hfr : (f r : ℝ) = (f s : ℝ) := congrArg (fun q : ℚ => (q : ℝ)) hfs
    rw [← hfr] at h2
    have heq : r - s = (r - (f r : ℝ)) + ((f r : ℝ) - s) := by ring
    have hle : |r - s| ≤ |r - (f r : ℝ)| + |(f r : ℝ) - s| := by
      rw [heq]
      exact abs_add_le _ _
    rw [abs_sub_comm (f r : ℝ) r] at h1
    linarith
  · exact Set.countable_univ.mono (Set.subset_univ _)

end BingH

namespace BingH

lemma exists_Ar {B : Set (Set X)} (hbB : TopologicalSpace.IsTopologicalBasis B) (r : ℝ) :
    ∃ A ∈ B, X.main r ∈ A ∧ A ⊆ Nb r 0 ∧ ∃ n : ℕ, Nb r n ⊆ A := by
  obtain ⟨A, hA, hrA, hAsub⟩ := hbB.exists_subset_of_mem_open (show X.main r ∈ Nb r 0 by simp)
    (hb0.isOpen ⟨Gen.N r 0, rfl⟩)
  refine ⟨A, hA, hrA, hAsub, ?_⟩
  obtain ⟨G, hG, hrG, hGA⟩ := hb0.exists_subset_of_mem_open hrA (hbB.isOpen hA)
  rcases hG with ⟨g, rfl⟩
  obtain ⟨n, hn⟩ := gen_set_mem_main hrG
  exact ⟨n, hn.symm ▸ hGA⟩

lemma exists_part {B : Set (Set X)} {D : Partition B} {A : Set X} (hA : A ∈ B) :
    ∃ P ∈ D.parts, A ∈ P := Partition.mem_iff_exists.1 hA

lemma exists_uncountable_fiber {α β : Type*} [Countable β] {f : α → β}
    (hα : ¬ (Set.univ : Set α).Countable) : ∃ b : β, ¬ (f ⁻¹' {b}).Countable := by
  by_contra h
  push_neg at h
  apply hα
  have huniv : (Set.univ : Set α) = ⋃ b : β, f ⁻¹' {b} := by
    ext x
    simp
  rw [huniv]
  exact Set.countable_iUnion h

end BingH

namespace BingH

lemma mem_Mb_iso_of_pair {p : UPair} {q : OPair} {k : ℕ}
    (hq : q.1 = (p.1.1, p.1.2) ∨ q.1 = (p.1.2, p.1.1)) : X.iso q k ∈ Mb p k := by
  apply mem_Mb.2
  right
  exact ⟨q, hq, k, le_refl k, rfl⟩

theorem not_sigmaD :
    ¬ ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
      Src.S_mo_467765.HasCountablePartition B Src.S_mo_467765.IsDiscreteFamily := by
  classical
  rintro ⟨B, hbB, D, hDcount, hDdisc⟩
  let A : ℝ → Set X := fun r => Classical.choose (exists_Ar hbB r)
  have hA : ∀ r, A r ∈ B ∧ X.main r ∈ A r ∧ A r ⊆ Nb r 0 ∧ ∃ n : ℕ, Nb r n ⊆ A r :=
    fun r => Classical.choose_spec (exists_Ar hbB r)
  let n : ℝ → ℕ := fun r => Classical.choose (hA r).2.2.2
  have hn : ∀ r, Nb r (n r) ⊆ A r := fun r => Classical.choose_spec (hA r).2.2.2
  let P : ℝ → Set (Set X) := fun r => Classical.choose (exists_part (D := D) (hA r).1)
  have hP : ∀ r, P r ∈ D.parts ∧ A r ∈ P r :=
    fun r => Classical.choose_spec (exists_part (D := D) (hA r).1)
  letI : Countable ↥D.parts := hDcount.to_subtype
  let f : ℝ → ℕ × ↥D.parts := fun r => (n r, ⟨P r, (hP r).1⟩)
  obtain ⟨⟨n0, P0⟩, hfiber⟩ := exists_uncountable_fiber (α := ℝ) (β := ℕ × ↥D.parts) (f := f)
    Cardinal.not_countable_real
  obtain ⟨r, hr, s, hs, hrs, hdist⟩ := exists_close_pair hfiber (rho_pos n0)
  have hfr : f r = (n0, P0) := by simpa using hr
  have hfs : f s = (n0, P0) := by simpa using hs
  have hnr : n r = n0 := congrArg Prod.fst hfr
  have hns : n s = n0 := congrArg Prod.fst hfs
  have hPr : P r = P0.val := congrArg (fun p : ℕ × ↥D.parts => (p.2 : Set (Set X))) hfr
  have hPs : P s = P0.val := congrArg (fun p : ℕ × ↥D.parts => (p.2 : Set (Set X))) hfs
  -- conflict point
  let pU : UPair := if h : r < s then ⟨(r, s), h⟩ else
    ⟨(s, r), lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hrs)⟩
  have hpair_r : ((⟨(r, s), hrs⟩ : OPair).1 = (pU.1.1, pU.1.2) ∨
      (⟨(r, s), hrs⟩ : OPair).1 = (pU.1.2, pU.1.1)) := by
    dsimp [pU]
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hpair_s : ((⟨(s, r), Ne.symm hrs⟩ : OPair).1 = (pU.1.1, pU.1.2) ∨
      (⟨(s, r), Ne.symm hrs⟩ : OPair).1 = (pU.1.2, pU.1.1)) := by
    dsimp [pU]
    split_ifs with h
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- discreteness at the conflict point
  obtain ⟨U, hUopen, hpU, hsub⟩ := hDdisc P0.val P0.property (X.conf pU)
  obtain ⟨G, hG, hpG, hGU⟩ := hb0.exists_subset_of_mem_open hpU hUopen
  rcases hG with ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := gen_set_mem_conf hpG
  have hMU : Mb pU k ⊆ U := hk.symm ▸ hGU
  -- the two chosen basis elements both meet U
  have hArU : (A r ∩ U).Nonempty := by
    refine ⟨X.iso ⟨(r, s), hrs⟩ k, ?_, ?_⟩
    · apply hn r
      rw [hnr]
      apply mem_Nb.2
      right
      refine ⟨⟨(r, s), hrs⟩, ?_, rfl, ?_⟩
      · exact mem_C.2 ⟨k, rfl⟩
      · exact hdist
    · apply hMU
      exact mem_Mb_iso_of_pair hpair_r
  have hAsU : (A s ∩ U).Nonempty := by
    refine ⟨X.iso ⟨(s, r), Ne.symm hrs⟩ k, ?_, ?_⟩
    · apply hn s
      rw [hns]
      apply mem_Nb.2
      right
      refine ⟨⟨(s, r), Ne.symm hrs⟩, ?_, rfl, ?_⟩
      · exact mem_C.2 ⟨k, rfl⟩
      · rwa [abs_sub_comm]
    · apply hMU
      exact mem_Mb_iso_of_pair hpair_s
  have hArP : A r ∈ P0.val := hPr ▸ (hP r).2
  have hAsP : A s ∈ P0.val := hPs ▸ (hP s).2
  have hEq : A r = A s := hsub ⟨hArP, hArU⟩ ⟨hAsP, hAsU⟩
  -- but the chosen elements are disjoint because their ambient basic neighborhoods are
  have hdis : Disjoint (Nb r 0) (Nb s 0) := disjoint_Nb_of_ne hrs
  have hmain : X.main r ∈ A s := hEq ▸ (hA r).2.1
  exact Set.disjoint_left.1 hdis (by simp) ((hA s).2.2.1 hmain)

end BingH

namespace Transfer

lemma isTopologicalBasis_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {B : Set (Set X)} (hb : TopologicalSpace.IsTopologicalBasis B) :
    TopologicalSpace.IsTopologicalBasis ((fun U : Set X => h '' U) '' B) := by
  apply TopologicalSpace.IsTopologicalBasis.of_hasBasis_nhds
  intro y
  have hbase := (hb.nhds_hasBasis (a := h.symm y)).map h
  rw [h.map_nhds_eq, h.apply_symm_apply] at hbase
  have h2 := hbase.to_image_id'
  apply h2.congr
  · intro t
    constructor
    · rintro ⟨s, ⟨hsB, hsy⟩, rfl⟩
      exact ⟨⟨s, hsB, rfl⟩, ⟨h.symm y, hsy, by simp⟩⟩
    · rintro ⟨⟨s, hsB, rfl⟩, hy⟩
      refine ⟨s, ⟨hsB, ?_⟩, rfl⟩
      obtain ⟨x, hxs, hxy⟩ := hy
      have hxx : x = h.symm y := by
        apply h.injective
        simpa using hxy
      rwa [← hxx]
  · intro t ht
    rfl

end Transfer

namespace Transfer

lemma locallyFinite_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {A : Set (Set X)} (hA : LocallyFinite (fun U : ↥A => U.val)) :
    LocallyFinite (fun U : ↥((fun U : Set X => h '' U) '' A) => U.val) := by
  let f : ↥A → ↥((fun U : Set X => h '' U) '' A) :=
    fun U => ⟨h '' U.val, ⟨U.val, U.property, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨V, ⟨U, hU, rfl⟩⟩
    exact ⟨⟨U, hU⟩, rfl⟩
  apply LocallyFinite.of_comp_surjective hf
  intro y
  obtain ⟨t, ht, hfin⟩ := hA (h.symm y)
  refine ⟨h '' t, ?_, ?_⟩
  · rw [mem_nhds_iff] at ht ⊢
    obtain ⟨u, hut, hu, hxu⟩ := ht
    exact ⟨h '' u, Set.image_mono hut, h.isOpenMap u hu, ⟨h.symm y, hxu, by simp⟩⟩
  · apply Set.Finite.subset hfin
    intro U hU
    obtain ⟨z, hz1, hz2⟩ := hU
    obtain ⟨x1, hx1, hx1'⟩ := hz1
    obtain ⟨x2, hx2, hx2'⟩ := hz2
    have hxx : x1 = x2 := h.injective (hx1'.trans hx2'.symm)
    subst hxx
    exact ⟨x1, hx1, hx2⟩

end Transfer

namespace Transfer

lemma discrete_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {A : Set (Set X)} (hA : Src.S_mo_467765.IsDiscreteFamily A) :
    Src.S_mo_467765.IsDiscreteFamily ((fun U : Set X => h '' U) '' A) := by
  intro y
  obtain ⟨U, hUopen, hyU, hsub⟩ := hA (h.symm y)
  refine ⟨h '' U, h.isOpenMap U hUopen, ⟨h.symm y, hyU, by simp⟩, ?_⟩
  intro V hV W hW
  rcases hV with ⟨⟨V0, hV0, rfl⟩, hVU⟩
  rcases hW with ⟨⟨W0, hW0, rfl⟩, hWU⟩
  have hV0U : (V0 ∩ U).Nonempty := by
    obtain ⟨z, hzV, hzU⟩ := hVU
    obtain ⟨x1, hx1, hx1'⟩ := hzV
    obtain ⟨x2, hx2, hx2'⟩ := hzU
    have hxx : x1 = x2 := h.injective (hx1'.trans hx2'.symm)
    exact ⟨x1, hx1, hxx ▸ hx2⟩
  have hW0U : (W0 ∩ U).Nonempty := by
    obtain ⟨z, hzW, hzU⟩ := hWU
    obtain ⟨x1, hx1, hx1'⟩ := hzW
    obtain ⟨x2, hx2, hx2'⟩ := hzU
    have hxx : x1 = x2 := h.injective (hx1'.trans hx2'.symm)
    exact ⟨x1, hx1, hxx ▸ hx2⟩
  exact congrArg (fun S : Set X => h '' S) (hsub ⟨hV0, hV0U⟩ ⟨hW0, hW0U⟩)

end Transfer

namespace Transfer

lemma hasCountablePartition_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {B : Set (Set X)} {P : Set (Set X) → Prop} {P' : Set (Set Y) → Prop}
    {D : Partition B} (hcount : D.parts.Countable) (hP : ∀ A ∈ D.parts, P A)
    (hP' : ∀ A ∈ D.parts, P' ((fun U : Set X => h '' U) '' A)) :
    Src.S_mo_467765.HasCountablePartition ((fun U : Set X => h '' U) '' B) P' := by
  let mapFam : Set (Set X) → Set (Set Y) := fun A => (fun U : Set X => h '' U) '' A
  have hinj : Function.Injective (Set.image (h : X → Y)) := Set.image_injective.2 h.injective
  have hpd : (mapFam '' D.parts).PairwiseDisjoint id := by
    intro U hU V hV hne
    rcases hU with ⟨U0, hU0, rfl⟩
    rcases hV with ⟨V0, hV0, rfl⟩
    apply Set.disjoint_left.2
    intro W hW1 hW2
    rcases hW1 with ⟨w1, hw1, hw1eq⟩
    rcases hW2 with ⟨w2, hw2, hw2eq⟩
    have hmap : (fun U : Set X => h '' U) w1 = (fun U : Set X => h '' U) w2 :=
      hw1eq.trans hw2eq.symm
    have hww : w1 = w2 := hinj hmap
    apply hne
    have hU0V0 : U0 = V0 := D.eq_of_mem_of_mem hU0 hV0 hw1 (hww ▸ hw2)
    exact congrArg mapFam hU0V0
  have hindep : sSupIndep (mapFam '' D.parts) := hpd.sSupIndep
  have hsSup : sSup (mapFam '' D.parts) = mapFam B := by
    rw [Set.sSup_eq_sUnion]
    ext W
    constructor
    · rintro ⟨U, ⟨U0, hU0, rfl⟩, hW⟩
      rcases hW with ⟨w, hw, rfl⟩
      exact ⟨w, D.subset_of_mem hU0 hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨U0, hU0, hwU0⟩ := Partition.mem_iff_exists.1 hw
      exact ⟨mapFam U0, ⟨U0, hU0, rfl⟩, ⟨w, hwU0, rfl⟩⟩
  refine ⟨Partition.removeBot (mapFam '' D.parts) hindep hsSup, ?_, ?_⟩
  · exact (hcount.image mapFam).mono Set.sdiff_subset
  · intro A hA
    rcases hA with ⟨⟨A0, hA0, rfl⟩, -⟩
    exact hP' A0 hA0

end Transfer


namespace Transfer

lemma no_sigmaD_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (hND : ¬ ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
      Src.S_mo_467765.HasCountablePartition B Src.S_mo_467765.IsDiscreteFamily) :
    ¬ ∃ B : Set (Set Y), TopologicalSpace.IsTopologicalBasis B ∧
      Src.S_mo_467765.HasCountablePartition B Src.S_mo_467765.IsDiscreteFamily := by
  rintro ⟨B', hb', D', hc', hd'⟩
  apply hND
  refine ⟨(fun U : Set Y => h.symm '' U) '' B', isTopologicalBasis_image h.symm hb', ?_⟩
  exact hasCountablePartition_image h.symm hc' hd'
    (fun A hA => discrete_image h.symm (hd' A hA))

lemma claim_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (hT2 : T2Space X)
    (hLF : ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
      Src.S_mo_467765.HasCountablePartition B
        (fun A => LocallyFinite (fun U : ↥A => U.val)))
    (hND : ¬ ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
      Src.S_mo_467765.HasCountablePartition B Src.S_mo_467765.IsDiscreteFamily) :
    T2Space Y ∧
      (∃ B : Set (Set Y), TopologicalSpace.IsTopologicalBasis B ∧
        Src.S_mo_467765.HasCountablePartition B
          (fun A => LocallyFinite (fun U : ↥A => U.val))) ∧
      ¬ ∃ B : Set (Set Y), TopologicalSpace.IsTopologicalBasis B ∧
        Src.S_mo_467765.HasCountablePartition B Src.S_mo_467765.IsDiscreteFamily := by
  refine ⟨h.t2Space, ?_, no_sigmaD_image h hND⟩
  obtain ⟨B, hb, D, hc, hP⟩ := hLF
  refine ⟨(fun U : Set X => h '' U) '' B, isTopologicalBasis_image h hb, ?_⟩
  exact hasCountablePartition_image h hc hP (fun A hA => locallyFinite_image h (hP A hA))

end Transfer

theorem Task.claim_holds : Src.S_mo_467765.Claim := by
  refine ⟨ULift.{_} BingH.X, inferInstance, ?_⟩
  exact Transfer.claim_image (Homeomorph.ulift.symm) BingH.t2
    ⟨BingH.B0, BingH.hb0, BingH.sigmaLF_partition⟩ BingH.not_sigmaD

end

namespace Bridge

lemma isLocallyFiniteFamily_of {X : Type} [TopologicalSpace X] {A : Set (Set X)}
    (hA : LocallyFinite (fun U : ↥A => U.val)) :
    OMA.S_mo_467765.IsLocallyFiniteFamily A := by
  intro x
  obtain ⟨t, ht, hfin⟩ := hA x
  obtain ⟨u, hut, hu, hxu⟩ := mem_nhds_iff.1 ht
  refine ⟨u, hu, hxu, ?_⟩
  apply (hfin.image Subtype.val).subset
  rintro V ⟨hVA, hVu⟩
  exact ⟨⟨V, hVA⟩, hVu.mono (Set.inter_subset_inter_right _ hut), rfl⟩

lemma sigmaLF_of {X : Type} [TopologicalSpace X]
    (h : ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
      Src.S_mo_467765.HasCountablePartition B (fun A => LocallyFinite (fun U : ↥A => U.val))) :
    OMA.S_mo_467765.HasSigmaLocallyFiniteBasis X := by
  classical
  obtain ⟨B, hB, D, hDc, hDlf⟩ := h
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 hDc
  refine ⟨fun n => if f n ∈ D.parts then f n else ∅, ?_, ?_⟩
  · intro n
    by_cases hn : f n ∈ D.parts
    · simp only [if_pos hn]
      exact isLocallyFiniteFamily_of (hDlf _ hn)
    · simp only [if_neg hn]
      intro x
      exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, by simp⟩
  · convert hB using 1
    ext V
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h : f n ∈ D.parts
      · rw [if_pos h] at hn
        exact D.subset_of_mem h hn
      · rw [if_neg h] at hn
        exact absurd hn (Set.notMem_empty V)
    · intro hV
      obtain ⟨P, hP, hVP⟩ : ∃ P ∈ D.parts, V ∈ P := Partition.mem_iff_exists.1 hV
      obtain ⟨n, hn⟩ := hf hP
      have hnP : f n ∈ D.parts := by rw [hn]; exact hP
      exact ⟨n, by rw [if_pos hnP, hn]; exact hVP⟩

lemma discrete_mono {X : Type} [TopologicalSpace X] {A A' : Set (Set X)} (hA : A' ⊆ A)
    (h : OMA.S_mo_467765.IsDiscreteFamily A) : Src.S_mo_467765.IsDiscreteFamily A' := by
  intro x
  obtain ⟨U, hU, hxU, hsub⟩ := h x
  exact ⟨U, hU, hxU, hsub.anti (fun V hV => ⟨hA hV.1, hV.2⟩)⟩

lemma partition_of_sigmaD {X : Type} [TopologicalSpace X]
    (h : OMA.S_mo_467765.HasSigmaDiscreteBasis X) :
    ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
      Src.S_mo_467765.HasCountablePartition B Src.S_mo_467765.IsDiscreteFamily := by
  obtain ⟨𝒰, h𝒰, hB⟩ := h
  let 𝒱 : ℕ → Set (Set X) := disjointed 𝒰
  have hpd : (Set.range 𝒱).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact disjoint_disjointed 𝒰 (fun hij => hne (congrArg 𝒱 hij))
  have hsSup : sSup (Set.range 𝒱) = ⋃ n, 𝒰 n := by
    rw [sSup_range]
    exact iSup_disjointed 𝒰
  refine ⟨⋃ n, 𝒰 n, hB, Partition.removeBot (Set.range 𝒱) hpd.sSupIndep hsSup, ?_, ?_⟩
  · exact (Set.countable_range 𝒱).mono Set.diff_subset
  · rintro A ⟨⟨n, rfl⟩, -⟩
    exact discrete_mono (disjointed_le 𝒰 n) (h𝒰 n)

end Bridge

theorem OMA.solution : type_of% @OMA.S_mo_467765.main := by
  obtain ⟨X, t, hT2, hLF, hND⟩ := Task.claim_holds.{0}
  letI : TopologicalSpace X := t
  exact ⟨X, t, hT2, Bridge.sigmaLF_of hLF, fun h => hND (Bridge.partition_of_sigmaD h)⟩
