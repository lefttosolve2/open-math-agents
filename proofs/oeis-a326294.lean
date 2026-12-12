import OMAStatements.S_oeis_a326294
import Mathlib

namespace W3

open scoped BigOperators
open OMA.S_oeis_a326294

def qa {n : ℕ} (E : Edges n) : Prop :=
  ∀ a b, Relation.ReflTransGen (Adj E) a b

theorem qs {n : ℕ} (E : Edges (n+2))
    (h : Allowed E) (b : Fin (n+2)) (hb : (0,b) ∈ E)
    (hmax : ∀ d, (0,d) ∈ E → d ≤ b) (a d : Fin (n+2))
    (had : (a,d) ∈ E) :
    a = 0 ∧ d ≤ b ∨ 0 < a ∧ a < b ∧ d = b ∨ b ≤ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl ⟨rfl, hmax d had⟩
  by_cases hab : a < b
  · have hap : 0 < a := pos_iff_ne_zero.mpr ha
    exact Or.inr (Or.inl ⟨hap, hab, h.2 0 b a d hb had hap hab⟩)
  · exact Or.inr (Or.inr (le_of_not_gt hab))

theorem zc {n : ℕ} {E : Edges (n+2)}
    (h : Allowed E) (b : Fin (n+2)) (hb : (0,b) ∈ E)
    (i : Fin (n+2)) (hip : 0 < i) (hib : i < b) (j : Fin (n+2))
    (hij : Adj E i j) : j = 0 ∨ j = b := by
  rcases hij with hij | hji
  · exact Or.inr (h.2 0 b i j hb hij hip hib)
  · by_cases hj : j = 0
    · exact Or.inl hj
    have hjp : 0 < j := pos_iff_ne_zero.mpr hj
    have hjb : j < b := lt_trans (h.1 j i hji) hib
    have heq := h.2 0 b j i hb hji hjp hjb
    exact (ne_of_lt hib heq).elim

theorem z3 {n : ℕ} {E : Edges (n+2)}
    (h : Allowed E) (b i j : Fin (n+2)) (hi : 0 < i) (hij : i < j) (hj : j < b)
    (hr : (i,b) ∈ E) (hl : (0,j) ∈ E) : False :=
  (ne_of_lt hj).symm (h.2 0 j i b hl hr hi hij)

theorem ql {n : ℕ} {E : Edges n} (h : qa E)
    {a b : Fin n} (hab : a ≠ b) : ∃ c, Adj E a c := by
  have go : ∀ b, Relation.ReflTransGen (Adj E) a b → b = a ∨ ∃ c, Adj E a c := by
    intro b walk
    induction walk with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | h'
      · exact Or.inr ⟨c, hbc⟩
      · exact Or.inr h'
  rcases go b (h a b) with heq | h'
  · exact (hab heq.symm).elim
  · exact h'

theorem qU {n : ℕ} {E : Edges (n+2)}
    (h : Allowed E) (hc : qa E) (b : Fin (n+2)) (hb : (0,b) ∈ E)
    (i : Fin (n+2)) (hip : 0 < i) (hib : i < b) :
    (0,i) ∈ E ∨ (i,b) ∈ E := by
  obtain ⟨j, hj⟩ := ql hc (ne_of_gt hip)
  rcases zc h b hb i hip hib j hj with hj0 | hjb
  · subst j
    rcases hj with hji | hji
    · exact (not_lt_of_gt hip (h.1 i 0 hji)).elim
    · exact Or.inl hji
  · subst j
    rcases hj with hji | hji
    · exact Or.inr hji
    · exact (not_lt_of_gt hib (h.1 b i hji)).elim

theorem zb {n : ℕ} {E : Edges (n+2)}
    (h : Allowed E) (hc : qa E) (b : Fin (n+2)) (hb : (0,b) ∈ E)
    (hmax : ∀ d, (0,d) ∈ E → d ≤ b)
    (u v : Fin (n+2)) (hu : b ≤ u) (hv : b ≤ v) :
    Relation.ReflTransGen (fun x y => Adj E x y ∧ b ≤ x ∧ b ≤ y) u v := by
  let r : Fin (n+2) → Fin (n+2) → Prop := fun x y => Adj E x y ∧ b ≤ x ∧ b ≤ y
  have hmove (x y : Fin (n+2)) (hxy : (x,y) ∈ E) :
      Relation.ReflTransGen r (max b x) (max b y) := by
    rcases qs E h b hb hmax x y hxy with hxy' | hxy' | hxy'
    · have hx : x ≤ b := by simp [hxy'.1]
      rw [max_eq_left hx, max_eq_left hxy'.2]
    · rw [max_eq_left (le_of_lt hxy'.2.1), hxy'.2.2, max_self]
    · have hy := le_trans hxy' (le_of_lt (h.1 x y hxy))
      rw [max_eq_right hxy', max_eq_right hy]
      exact Relation.ReflTransGen.single ⟨Or.inl hxy, hxy', hy⟩
  have hmap (x y : Fin (n+2)) (hxy : Adj E x y) :
      Relation.ReflTransGen r (max b x) (max b y) := by
    rcases hxy with hxy | hyx
    · exact hmove x y hxy
    · exact Relation.ReflTransGen.mono
        (fun _ _ h => ⟨Or.symm h.1, h.2.2, h.2.1⟩) (max b x) (max b y)
        (Relation.ReflTransGen.swap (max b x) (max b y) (hmove y x hyx))
  have hmap' : Relation.ReflTransGen r (max b u) (max b v) :=
    Relation.ReflTransGen.lift' (max b) hmap u v (hc u v)
  rwa [max_eq_right hu, max_eq_right hv] at hmap'

/-- The normalized covering count, indexed by one less than the number of
vertices. The proof will identify these numbers with the literal edge sets. -/
def qm : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (k+2) => 4 * 3^k

/-- Given the covering-graph count, taking the binomial transform proves the
OEIS comparison with the empty graph counted once. -/
theorem z2 (n : ℕ) :
    (n+2).choose 2 +
      (∑ k ∈ Finset.range n, (n+2).choose (k+3) * qm (k+2)) = Target n := by
  have e (k : ℕ) : (n + 3).choose (k + 3) =
      (n + 2).choose (k + 3) + (n + 2).choose (k + 2) := by
    rw [show n+3 = (n+2)+1 by omega, show k+3 = (k+2)+1 by omega, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one, add_comm]
  have hwhole : Target n =
      (∑ k ∈ Finset.range (n+1), (n+2).choose (k+3) * 3^k) +
      (∑ k ∈ Finset.range (n+1), (n+2).choose (k+2) * 3^k) := by
    simp only [Target, e, add_mul, Finset.sum_add_distrib]
  rw [hwhole, Finset.sum_range_succ (f := fun k => (n+2).choose (k+3) * 3^k),
      Finset.sum_range_succ' (f := fun k => (n+2).choose (k+2) * 3^k)]
  simp only [Nat.choose_eq_zero_of_lt (show n+2 < n+3 by omega), zero_mul, add_zero,
    pow_zero, mul_one, zero_add, show ∀ k : ℕ, k+1+2=k+3 by omega]
  calc
    _ = (n+2).choose 2 +
        ∑ k ∈ Finset.range n, ((n+2).choose (k+3) * 3^(k+1) + (n+2).choose (k+3) * 3^k) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [qm, pow_succ]
      ring
    _ = _ := by rw [Finset.sum_add_distrib]; ac_rfl

/-- 0 denotes left-only, 1 denotes both edges, and 2 denotes right-only. -/
def q1 (s : ℕ) :=
  {f : Fin s → Fin 3 // ∀ i j, i < j → f i = 0 ∨ f j = 2}

noncomputable instance (s : ℕ) : Fintype (q1 s) := by
  classical
  unfold q1
  infer_instance

private def qV {s : ℕ} (p : q1 s) : q1 (s+1) :=
  ⟨Fin.cases 0 p.1, by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _
      exact Or.inl rfl
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact (Fin.not_lt_zero _ hij).elim
      · intro hij
        exact p.2 i' j' (Fin.succ_lt_succ_iff.mp hij)⟩

private def qK {s : ℕ} (c : Fin 2) : q1 (s+1) :=
  ⟨Fin.cases (Fin.succ c) (fun _ => 2), by
    intro i j
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro hij
      exact (Fin.not_lt_zero _ hij).elim
    · intro _
      exact Or.inr rfl⟩

private def zh {s : ℕ} (p : q1 (s+1)) : q1 s :=
  ⟨fun i => p.1 i.succ, fun i j h => p.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr h)⟩

private noncomputable def zo (s : ℕ) : q1 s ⊕ Fin 2 ≃ q1 (s+1) :=
  Equiv.ofBijective (Sum.elim qV qK) <| by
    constructor
    · intro a b hab
      cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
      · exact congrArg Sum.inl (congrArg zh hab)
      · have h0 := congrArg (fun p : q1 (s+1) => p.1 0) hab
        simp [qV, qK] at h0
        exact (Fin.succ_ne_zero _ h0.symm).elim
      · have h0 := congrArg (fun p : q1 (s+1) => p.1 0) hab
        simp [qV, qK] at h0
      · have h0 := congrArg (fun p : q1 (s+1) => p.1 0) hab
        exact congrArg Sum.inr (Fin.succ_injective _ h0)
    · intro p
      by_cases h0 : p.1 0 = 0
      · refine ⟨Sum.inl (zh p), Subtype.ext ?_⟩
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact h0.symm
        · rfl
      · let c : Fin 2 := (p.1 0).pred h0
        refine ⟨Sum.inr c, Subtype.ext ?_⟩
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact Fin.succ_pred (p.1 0) h0
        · rcases p.2 0 i'.succ (Fin.succ_pos _) with he | he
          · exact (h0 he).elim
          · exact he.symm

theorem z8 (s : ℕ) : Fintype.card (q1 s) = 2*s+1 := by
  induction s with
  | zero =>
    have h : Unique (q1 0) := by
      refine { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩, uniq := ?_ }
      intro p
      apply Subtype.ext
      exact funext fun i => Fin.elim0 i
    rw [Fintype.card_unique]
  | succ s ih =>
    rw [← Fintype.card_congr (zo s), Fintype.card_sum, Fintype.card_fin, ih]
    omega

theorem qF (d : ℕ → ℕ) (h0 : d 0 = 1)
    (hr : ∀ n, d (n+1) =
      ∑ k ∈ Finset.range (n+1), (2*(n-k)+1)*d k) :
    ∀ n, d n = qm n := by
  have h1 : d 1 = 1 := by simpa [h0] using hr 0
  have hdiff (n : ℕ) : d (n+2) = 2*d (n+1) + 2*∑ k ∈ Finset.range (n+1), d k := by
    have hsum : (∑ k ∈ Finset.range (n+1), (2*(n+1-k)+1)*d k) =
        (∑ k ∈ Finset.range (n+1), (2*(n-k)+1)*d k) +
        (∑ k ∈ Finset.range (n+1), 2*d k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by simpa using Finset.mem_range.mp hk
      rw [show n+1-k = n-k+1 by omega]
      ring
    calc
      d (n+2) = (∑ k ∈ Finset.range (n+1), (2*(n+1-k)+1)*d k) + d (n+1) := by
        rw [hr (n+1), Finset.sum_range_succ]
        simp
      _ = _ := by rw [hsum, ← hr, ← Finset.mul_sum]; omega
  have h2 : d 2 = 4 := by simpa [h0, h1] using hdiff 0
  have hstep (n : ℕ) : d (n+3) = 3*d (n+2) := by
    have hprev := hdiff n
    have hnext := hdiff (n+1)
    rw [Finset.sum_range_succ] at hnext
    change d (n+3) = 2*d (n+2) + 2*((∑ k ∈ Finset.range (n+1), d k) + d (n+1)) at hnext
    omega
  intro n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | n+2 =>
    induction n with
    | zero => simpa [qm] using h2
    | succ n ih =>
      change d (n+3) = 4*3^(n+1)
      rw [hstep, ih, qm, pow_succ]
      ring

def q6 (n : ℕ) := {e : Edges n // Allowed e ∧ qa e}

noncomputable instance (n : ℕ) : Fintype (q6 n) := by
  classical
  unfold q6
  infer_instance

def q0 {n : ℕ} (s : Fin (n+1)) : Fin (n+2) := s.succ

def q8 {n : ℕ} (s : Fin (n+1)) (i : Fin s.val) : Fin (n+2) :=
  ⟨i.val+1, by omega⟩

def q4 {n : ℕ} (s : Fin (n+1)) (i : Fin (n+1-s.val)) : Fin (n+2) :=
  ⟨s.val+1+i.val, by omega⟩

theorem qh {n : ℕ} (s : Fin (n+1)) : 0 < q0 s := Fin.succ_pos _

theorem qb {n : ℕ} (s : Fin (n+1)) (i : Fin s.val) :
    0 < q8 s i := by
  change 0 < i.val+1
  omega

theorem q5 {n : ℕ} (s : Fin (n+1)) (i : Fin s.val) :
    q8 s i < q0 s := by
  change i.val + 1 < s.val + 1
  omega

theorem q2 {n : ℕ} (s : Fin (n+1)) (i : Fin (n+1-s.val)) :
    q0 s ≤ q4 s i := by
  change s.val + 1 ≤ s.val + 1 + i.val
  omega

theorem qe {n : ℕ} (s : Fin (n+1))
    (i j : Fin (n+1-s.val)) : q4 s i < q4 s j ↔ i < j := by
  change s.val+1+i.val < s.val+1+j.val ↔ i.val < j.val
  omega

theorem qz {n : ℕ} (s : Fin (n+1)) : Function.Injective (q8 s) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  change i.val+1=j.val+1 at h
  omega

theorem qo {n : ℕ} (s : Fin (n+1)) : Function.Injective (q4 s) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  change s.val+1+i.val=s.val+1+j.val at h
  omega

theorem qu {n : ℕ} (s : Fin (n+1)) (a : Fin (n+2))
    (ha : 0 < a) (hb : a < q0 s) : ∃ i, q8 s i = a := by
  have ha' : 0 < a.val := ha
  have hb' : a.val < s.val+1 := hb
  exact ⟨⟨a.val-1, by omega⟩, Fin.ext (by change a.val-1+1=a.val; omega)⟩

theorem qt {n : ℕ} (s : Fin (n+1)) (a : Fin (n+2))
    (ha : q0 s ≤ a) : ∃ i, q4 s i = a := by
  have h' : s.val+1 ≤ a.val := ha
  exact ⟨⟨a.val-(s.val+1), by omega⟩,
    Fin.ext (by change s.val+1+(a.val-(s.val+1))=a.val; omega)⟩

def zg {n : ℕ} (s : Fin (n+1)) (p : q1 s.val)
    (e : Edges (n+1-s.val)) (a d : Fin (n+2)) : Prop :=
  (a = 0 ∧ d = q0 s) ∨
  (∃ i, a = 0 ∧ d = q8 s i ∧ p.1 i ≠ 2) ∨
  (∃ i, a = q8 s i ∧ d = q0 s ∧ p.1 i ≠ 0) ∨
  (∃ i j, a = q4 s i ∧ d = q4 s j ∧ (i,j) ∈ e)

noncomputable def qd {n : ℕ} (s : Fin (n+1)) (p : q1 s.val)
    (e : Edges (n+1-s.val)) : Edges (n+2) := by
  classical
  exact Finset.univ.filter fun ad => zg s p e ad.1 ad.2

@[simp] theorem q3 {n : ℕ} {s : Fin (n+1)} {p : q1 s.val}
    {e : Edges (n+1-s.val)} {a d : Fin (n+2)} :
    (a,d) ∈ qd s p e ↔ zg s p e a d := by
  simp [qd]

theorem z9 {n : ℕ} {s : Fin (n+1)} {p : q1 s.val}
    {e : Edges (n+1-s.val)} (he : Allowed e) {a d : Fin (n+2)}
    (h : zg s p e a d) : a < d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl, _⟩ | ⟨i, rfl, rfl, _⟩ | ⟨i,j,rfl,rfl,hij⟩
  · exact qh s
  · exact qb s i
  · exact q5 s i
  · exact (qe s i j).2 (he.1 i j hij)

theorem za {n : ℕ} {s : Fin (n+1)} {p : q1 s.val}
    {e : Edges (n+1-s.val)} (he : Allowed e) : Allowed (qd s p e) := by
  refine ⟨fun _ _ h => z9 he (q3.mp h), ?_⟩
  intro a b c d hab hcd hac hcb
  simp only [q3] at hab hcd
  rcases hab with ⟨rfl, rfl⟩ | ⟨i,rfl,rfl,hpi⟩ | ⟨i,rfl,rfl,_⟩ | ⟨i,j,rfl,rfl,hij⟩
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,k,rfl,rfl,_⟩
    · exact (lt_irrefl _ hac).elim
    · exact (lt_irrefl _ hac).elim
    · rfl
    · exact (not_lt_of_ge (q2 s j) hcb).elim
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,rfl,rfl,hpj⟩ | ⟨j,k,rfl,rfl,_⟩
    · exact (lt_irrefl _ hac).elim
    · exact (lt_irrefl _ hac).elim
    · have hij : j < i := by
        change j.val+1 < i.val+1 at hcb
        exact Nat.lt_of_succ_lt_succ hcb
      exact (p.2 j i hij).elim (fun hp => (hpj hp).elim) (fun hp => (hpi hp).elim)
    · exact (not_lt_of_ge (le_trans (le_of_lt (q5 s i))
        (q2 s j)) hcb).elim
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,k,rfl,rfl,_⟩
    · exact (not_lt_of_ge (le_of_lt (qb s i)) hac).elim
    · exact (not_lt_of_ge (le_of_lt (qb s i)) hac).elim
    · rfl
    · exact (not_lt_of_ge (q2 s j) hcb).elim
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨k,rfl,rfl,_⟩ | ⟨k,rfl,rfl,_⟩ | ⟨k,l,rfl,rfl,hkl⟩
    · exact (not_lt_of_ge (le_trans (le_of_lt (qh s))
        (q2 s i)) hac).elim
    · exact (not_lt_of_ge (le_trans (le_of_lt (qh s))
        (q2 s i)) hac).elim
    · exact (not_lt_of_ge (le_trans (le_of_lt (q5 s k))
        (q2 s i)) hac).elim
    · exact congrArg (q4 s) (he.2 i j k l hij hkl
        ((qe s i k).1 hac) ((qe s k j).1 hcb))

def z6 {n : ℕ} (s : Fin (n+1)) : Fin (n+1-s.val) := ⟨0, by omega⟩

theorem zi {n : ℕ} (s : Fin (n+1)) :
    q4 s (z6 s) = q0 s := Fin.ext (by simp [q4, z6, q0])

theorem zn {n : ℕ} {E : Edges n} {u v : Fin n}
    (h : Relation.ReflTransGen (Adj E) u v) :
    Relation.ReflTransGen (Adj E) v u :=
  Relation.ReflTransGen.mono (fun _ _ h' => Or.symm h') v u (Relation.ReflTransGen.swap v u h)

theorem qZ {n : ℕ} {s : Fin (n+1)} {p : q1 s.val}
    {e : Edges (n+1-s.val)} (he : qa e) : qa (qd s p e) := by
  have hbase : Adj (qd s p e) 0 (q0 s) :=
    Or.inl (q3.mpr (Or.inl ⟨rfl,rfl⟩))
  have toB (u : Fin (n+2)) :
      Relation.ReflTransGen (Adj (qd s p e)) u (q0 s) := by
    by_cases h0 : u = 0
    · subst u
      exact .single hbase
    by_cases hlt : u < q0 s
    · obtain ⟨i, rfl⟩ := qu s u (pos_iff_ne_zero.mpr h0) hlt
      by_cases hp : p.1 i = 0
      · have hleft : Adj (qd s p e) (q8 s i) 0 :=
          Or.inr (q3.mpr (Or.inr (Or.inl ⟨i,rfl,rfl,by simp [hp]⟩)))
        exact .head hleft (.single hbase)
      · exact .single (Or.inl (q3.mpr (Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl,hp⟩)))))
    · obtain ⟨i, rfl⟩ := qt s u (le_of_not_gt hlt)
      rw [← zi s]
      apply Relation.ReflTransGen.lift (q4 s) _ i (z6 s) (he i (z6 s))
      intro j k hjk
      rcases hjk with hjk | hkj
      · exact Or.inl (q3.mpr (Or.inr (Or.inr (Or.inr ⟨j,k,rfl,rfl,hjk⟩))))
      · exact Or.inr (q3.mpr (Or.inr (Or.inr (Or.inr ⟨k,j,rfl,rfl,hkj⟩))))
  intro u v
  exact (toB u).trans (zn (toB v))

theorem qJ {n : ℕ} {s : Fin (n+1)} {p : q1 s.val}
    {e : Edges (n+1-s.val)} {d : Fin (n+2)} (h : (0,d) ∈ qd s p e) : d ≤ q0 s := by
  rcases q3.mp h with ⟨_,rfl⟩ | ⟨i,_,rfl,_⟩ | ⟨i,hi,_,_⟩ | ⟨i,j,hi,_,_⟩
  · exact le_rfl
  · exact le_of_lt (q5 s i)
  · exact (ne_of_gt (qb s i) hi.symm).elim
  · exact (ne_of_gt (lt_of_lt_of_le (qh s) (q2 s i)) hi.symm).elim

theorem qH {n : ℕ} {s : Fin (n+1)} {p : q1 s.val}
    {e : Edges (n+1-s.val)} (i : Fin s.val) :
    (0,q8 s i) ∈ qd s p e ↔ p.1 i ≠ 2 := by
  constructor
  · intro hi
    rcases q3.mp hi with ⟨_,hi⟩ | ⟨j,_,hij,hj⟩ | ⟨j,hj,_,_⟩ | ⟨j,k,hj,_,_⟩
    · exact (ne_of_lt (q5 s i) hi).elim
    · simpa [qz s hij] using hj
    · exact (ne_of_gt (qb s j) hj.symm).elim
    · exact (ne_of_gt (lt_of_lt_of_le (qh s) (q2 s j)) hj.symm).elim
  · exact fun hi => q3.mpr (Or.inr (Or.inl ⟨i,rfl,rfl,hi⟩))

theorem qA {n : ℕ} {s : Fin (n+1)} {p : q1 s.val}
    {e : Edges (n+1-s.val)} (i : Fin s.val) :
    (q8 s i,q0 s) ∈ qd s p e ↔ p.1 i ≠ 0 := by
  constructor
  · intro hi
    rcases q3.mp hi with ⟨hi,_⟩ | ⟨j,hj,_,_⟩ | ⟨j,hij,_,hj⟩ | ⟨j,k,hj,_,_⟩
    · exact (ne_of_gt (qb s i) hi).elim
    · exact (ne_of_gt (qb s i) hj).elim
    · simpa [qz s hij] using hj
    · exact (ne_of_lt (lt_of_lt_of_le (q5 s i)
        (q2 s j)) hj).elim
  · exact fun hi => q3.mpr (Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl,hi⟩)))

theorem qG {n : ℕ} {s : Fin (n+1)} {p : q1 s.val}
    {e : Edges (n+1-s.val)} (i j : Fin (n+1-s.val)) :
    (q4 s i,q4 s j) ∈ qd s p e ↔ (i,j) ∈ e := by
  constructor
  · intro hi
    have hpi := lt_of_lt_of_le (qh s) (q2 s i)
    rcases q3.mp hi with ⟨hi,_⟩ | ⟨k,hk,_,_⟩ | ⟨k,hk,_,_⟩ | ⟨k,l,hik,hjl,hkl⟩
    · exact (ne_of_gt hpi hi).elim
    · exact (ne_of_gt hpi hk).elim
    · exact (ne_of_gt (lt_of_lt_of_le (q5 s k)
        (q2 s i)) hk).elim
    · simpa [qo s hik, qo s hjl] using hkl
  · exact fun hi => q3.mpr (Or.inr (Or.inr (Or.inr ⟨i,j,rfl,rfl,hi⟩)))

def qk {n : ℕ} (s : Fin (n+1)) (a : Fin (n+2)) : Fin (n+1-s.val) :=
  ⟨a.val-(s.val+1), by omega⟩

theorem qy {n : ℕ} (s : Fin (n+1)) (a : Fin (n+2))
    (ha : q0 s ≤ a) : q4 s (qk s a) = a := by
  apply Fin.ext
  change s.val+1+(a.val-(s.val+1))=a.val
  have h : s.val+1 ≤ a.val := ha
  omega

theorem qY {n : ℕ} (s : Fin (n+1)) (i : Fin (n+1-s.val)) :
    qk s (q4 s i) = i := by
  apply Fin.ext
  change s.val+1+i.val-(s.val+1)=i.val
  omega

noncomputable def qj {n : ℕ} (s : Fin (n+1)) (E : Edges (n+2)) :
    Edges (n+1-s.val) := by
  classical
  exact Finset.univ.filter fun ij => (q4 s ij.1, q4 s ij.2) ∈ E

@[simp] theorem qg {n : ℕ} {s : Fin (n+1)} {E : Edges (n+2)}
    {i j : Fin (n+1-s.val)} :
    (i,j) ∈ qj s E ↔ (q4 s i,q4 s j) ∈ E := by
  simp [qj]

theorem qQ {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)}
    (h : Allowed E) : Allowed (qj s E) := by
  constructor
  · intro i j hij
    exact (qe s i j).1 (h.1 _ _ (qg.mp hij))
  · intro i j k l hij hkl hik hkj
    apply qo s
    exact h.2 _ _ _ _ (qg.mp hij) (qg.mp hkl)
      ((qe s i k).2 hik) ((qe s k j).2 hkj)

theorem qL {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)}
    (h : Allowed E) (hc : qa E) (hb : (0,q0 s) ∈ E)
    (hmax : ∀ d, (0,d) ∈ E → d ≤ q0 s) : qa (qj s E) := by
  intro i j
  have hw := zb h hc (q0 s) hb hmax (q4 s i) (q4 s j)
    (q2 s i) (q2 s j)
  have hmap (a d : Fin (n+2)) (ha : Adj E a d ∧ q0 s ≤ a ∧ q0 s ≤ d) :
      Adj (qj s E) (qk s a) (qk s d) := by
    obtain ⟨had, hpa, hpd⟩ := ha
    simpa only [Adj, qg, qy s a hpa, qy s d hpd] using had
  have hmapped : Relation.ReflTransGen (Adj (qj s E))
      (qk s (q4 s i)) (qk s (q4 s j)) :=
    Relation.ReflTransGen.lift (qk s) hmap (q4 s i) (q4 s j) hw
  simpa only [qY] using hmapped

def qB {n : ℕ} (s : Fin (n+1)) (E : Edges (n+2)) (i : Fin s.val) : Fin 3 :=
  if (0,q8 s i) ∈ E then
    if (q8 s i,q0 s) ∈ E then 1 else 0
  else 2

theorem qD {n : ℕ} (s : Fin (n+1)) (E : Edges (n+2)) (i : Fin s.val) :
    qB s E i ≠ 2 ↔ (0,q8 s i) ∈ E := by
  by_cases hl : (0,q8 s i) ∈ E <;> by_cases hr : (q8 s i,q0 s) ∈ E
  all_goals simp [qB, hl, hr]

theorem qw {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)} (h : Allowed E)
    (hc : qa E) (hb : (0,q0 s) ∈ E) (i : Fin s.val) :
    qB s E i ≠ 0 ↔ (q8 s i,q0 s) ∈ E := by
  rcases qU h hc _ hb _ (qb s i) (q5 s i) with hl | hr
  · by_cases hr : (q8 s i,q0 s) ∈ E <;> simp [qB, hl, hr]
  · by_cases hl : (0,q8 s i) ∈ E <;> simp [qB, hl, hr]

def z1 {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)} (h : Allowed E)
    (hc : qa E) (hb : (0,q0 s) ∈ E) : q1 s.val :=
  ⟨qB s E, by
    intro i j hij
    by_contra! hcontra
    apply z3 h (q0 s) (q8 s i) (q8 s j)
      (qb s i) _ (q5 s j)
      ((qw s h hc hb i).1 hcontra.1) ((qD s E j).1 hcontra.2)
    change i.val+1 < j.val+1
    exact Nat.succ_lt_succ hij⟩

theorem qR {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)} (h : Allowed E)
    (hc : qa E) (hb : (0,q0 s) ∈ E) (hmax : ∀ d, (0,d) ∈ E → d ≤ q0 s) :
    qd s (z1 s h hc hb) (qj s E) = E := by
  ext ⟨a,d⟩
  constructor
  · intro had
    rcases q3.mp had with ⟨rfl,rfl⟩ | ⟨i,rfl,rfl,hi⟩ | ⟨i,rfl,rfl,hi⟩ | ⟨i,j,rfl,rfl,hij⟩
    · exact hb
    · exact (qD s E i).1 hi
    · exact (qw s h hc hb i).1 hi
    · exact qg.mp hij
  · intro had
    rcases qs E h _ hb hmax a d had with ⟨ha,hd⟩ | ⟨ha,hab,hd⟩ | ha
    · subst a
      rcases eq_or_lt_of_le hd with hde | hdl
      · exact q3.mpr (Or.inl ⟨rfl,hde⟩)
      · obtain ⟨i, rfl⟩ := qu s d (h.1 0 d had) hdl
        exact q3.mpr (Or.inr (Or.inl ⟨i,rfl,rfl,(qD s E i).2 had⟩))
    · obtain ⟨i, rfl⟩ := qu s a ha hab
      subst d
      exact q3.mpr (Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl,(qw s h hc hb i).2 had⟩)))
    · obtain ⟨i, rfl⟩ := qt s a ha
      obtain ⟨j, rfl⟩ := qt s d (le_trans ha (le_of_lt (h.1 _ _ had)))
      exact q3.mpr (Or.inr (Or.inr (Or.inr ⟨i,j,rfl,rfl,qg.mpr had⟩)))

theorem qP {n : ℕ} {E : Edges (n+2)} (h : Allowed E) (hc : qa E) :
    ∃ b : Fin (n+2), (0,b) ∈ E ∧ ∀ d, (0,d) ∈ E → d ≤ b := by
  obtain ⟨j, hj⟩ := ql hc (show (0 : Fin (n+2)) ≠ 1 by simp)
  have hj' : (0,j) ∈ E := by
    rcases hj with hj | hj
    · exact hj
    · exact (Fin.not_lt_zero _ (h.1 _ _ hj)).elim
  let neighbors : Finset (Fin (n+2)) := Finset.univ.filter (fun j => (0,j) ∈ E)
  have hnon : neighbors.Nonempty := ⟨j, by simpa [neighbors] using hj'⟩
  exact ⟨neighbors.max' hnon, by simpa [neighbors] using neighbors.max'_mem hnon,
    fun d hd => neighbors.le_max' _ (by simpa [neighbors] using hd)⟩

noncomputable def qN {n : ℕ}
    (data : Σ s : Fin (n+1), q1 s.val × q6 (n+1-s.val)) :
    q6 (n+2) :=
  ⟨qd data.1 data.2.1 data.2.2.1,
    za data.2.2.2.1,
    qZ data.2.2.2.2⟩

theorem qM (n : ℕ) : Function.Surjective (qN (n := n)) := by
  intro e
  obtain ⟨b,hb,hmax⟩ := qP e.2.1 e.2.2
  have hb0 := ne_of_gt (e.2.1.1 0 b hb)
  let s : Fin (n+1) := b.pred hb0
  have hs : q0 s = b := Fin.succ_pred b hb0
  rw [← hs] at hb hmax
  let p := z1 s e.2.1 e.2.2 hb
  let t : q6 (n+1-s.val) := ⟨qj s e.1, qQ s e.2.1,
    qL s e.2.1 e.2.2 hb hmax⟩
  exact ⟨⟨s,p,t⟩, Subtype.ext (qR s e.2.1 e.2.2 hb hmax)⟩

theorem qO (n : ℕ) : Function.Injective (qN (n := n)) := by
  rintro ⟨s,p,e⟩ ⟨s',p',e'⟩ h
  have heq : qd s p e.1 = qd s' p' e'.1 := congrArg Subtype.val h
  have heq_b : q0 s = q0 s' := by
    have hm : (0,q0 s) ∈ qd s p e.1 := q3.mpr (Or.inl ⟨rfl,rfl⟩)
    have hm' : (0,q0 s') ∈ qd s' p' e'.1 := q3.mpr (Or.inl ⟨rfl,rfl⟩)
    rw [heq] at hm
    rw [← heq] at hm'
    exact le_antisymm (qJ hm) (qJ hm')
  have heq_s : s = s' := Fin.succ_injective _ heq_b
  subst s'
  have heq_p : p = p' := by
    apply Subtype.ext
    funext i
    have hleft : p.1 i ≠ 2 ↔ p'.1 i ≠ 2 := by
      rw [← qH (e := e.1), ← qH (e := e'.1), heq]
    have hright : p.1 i ≠ 0 ↔ p'.1 i ≠ 0 := by
      rw [← qA (e := e.1), ← qA (e := e'.1), heq]
    omega
  have heq_e : e = e' := by
    apply Subtype.ext
    ext ⟨i,j⟩
    rw [← qG (p := p), ← qG (p := p'), heq]
  subst p'
  subst e'
  rfl

noncomputable def zl (n : ℕ) :
    (Σ s : Fin (n+1), q1 s.val × q6 (n+1-s.val)) ≃ q6 (n+2) :=
  Equiv.ofBijective qN ⟨qO n, qM n⟩

theorem qW : Fintype.card (q6 1) = 1 := by
  have h : Unique (q6 1) := by
    refine { default := ⟨∅, ⟨by simp, by simp⟩, ?_⟩, uniq := ?_ }
    · intro a b
      obtain rfl := Subsingleton.elim a b
      rfl
    · intro e
      apply Subtype.ext
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ hab
      exact (lt_irrefl _ ((Subsingleton.elim b a) ▸ e.2.1.1 a b hab))
  rw [Fintype.card_unique]

theorem zf (n : ℕ) : Fintype.card (q6 (n+1)) = qm n := by
  let d (k : ℕ) := Fintype.card (q6 (k+1))
  have hr (k : ℕ) : d (k+1) =
      ∑ s ∈ Finset.range (k+1), (2*(k-s)+1)*d s := by
    unfold d
    change Fintype.card (q6 (k+2)) = _
    rw [← Fintype.card_congr (zl k), Fintype.card_sigma]
    simp only [Fintype.card_prod, z8]
    rw [Fin.sum_univ_eq_sum_range (fun s => (2*s+1) * Fintype.card (q6 (k+1-s)))]
    rw [← Finset.sum_range_reflect (fun s => (2*s+1) * Fintype.card (q6 (k+1-s)))]
    apply Finset.sum_congr rfl
    intro s hs
    have hsk : s ≤ k := by simpa using Finset.mem_range.mp hs
    have hsub' : k+1-(k-s) = s+1 := by omega
    simp [hsub']
  exact qF d qW hr n

noncomputable def vertices {n : ℕ} (E : Edges n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Incident E)

@[simp] theorem qf {n : ℕ} {E : Edges n} {a : Fin n} :
    a ∈ vertices E ↔ Incident E a := by simp [vertices]

theorem z0 {n : ℕ} {E : Edges n} {a b : Fin n} (h : (a,b) ∈ E) :
    Incident E a := ⟨b, Or.inl h⟩

theorem qT {n : ℕ} {E : Edges n} {a b : Fin n} (h : (a,b) ∈ E) :
    Incident E b := ⟨a, Or.inr h⟩

theorem qS {n : ℕ} {E : Edges n} (h : Allowed E) (hne : E.Nonempty) :
    2 ≤ (vertices E).card := by
  obtain ⟨⟨a,b⟩, hab⟩ := hne
  exact Finset.one_lt_card.mpr ⟨a,qf.mpr (z0 hab),
    b,qf.mpr (qT hab),ne_of_lt (h.1 _ _ hab)⟩

def q9 {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) : Fin (m+2) ↪o Fin n :=
  S.val.orderEmbOfFin S.prop

theorem qC {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (i : Fin (m+2)) :
    q9 S i ∈ S.val := Finset.orderEmbOfFin_mem _ _ _

def qi {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (a : Fin n) : Fin (m+2) :=
  if ha : a ∈ S.val then (S.val.orderIsoOfFin S.prop).symm ⟨a,ha⟩ else 0

theorem q7 {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) {a : Fin n}
    (ha : a ∈ S.val) : q9 S (qi S a) = a := by
  rw [qi, dif_pos ha]
  change ((S.val.orderIsoOfFin S.prop) ((S.val.orderIsoOfFin S.prop).symm ⟨a,ha⟩)).val = a
  rw [OrderIso.apply_symm_apply]

@[simp] theorem zp {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (i : Fin (m+2)) :
    qi S (q9 S i) = i := by
  apply (q9 S).injective
  exact q7 S (qC S i)

def qq {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (E : Edges (m+2)) : Edges n :=
  E.map ((q9 S).toEmbedding.prodMap (q9 S).toEmbedding)

theorem qc {n m : ℕ} {S : Set.powersetCard (Fin n) (m+2)} {E : Edges (m+2)}
    {a b : Fin n} : (a,b) ∈ qq S E ↔
      ∃ i j, (i,j) ∈ E ∧ q9 S i = a ∧ q9 S j = b := by
  simp [qq, Finset.mem_map, Prod.exists, Prod.ext_iff, Function.Embedding.prodMap]

theorem zd {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges (m+2)} (h : Allowed E) : Allowed (qq S E) := by
  constructor
  · intro a b hab
    obtain ⟨i,j,hij,rfl,rfl⟩ := qc.mp hab
    exact (q9 S).lt_iff_lt.mpr (h.1 i j hij)
  · intro a b c d hab hcd hac hcb
    obtain ⟨i,j,hij,rfl,rfl⟩ := qc.mp hab
    obtain ⟨k,l,hkl,rfl,rfl⟩ := qc.mp hcd
    exact congrArg (q9 S) (h.2 _ _ _ _ hij hkl
      ((q9 S).lt_iff_lt.mp hac) ((q9 S).lt_iff_lt.mp hcb))

theorem qr {n m : ℕ} {S : Set.powersetCard (Fin n) (m+2)}
    {E : Edges (m+2)} {a : Fin n} (ha : Incident (qq S E) a) : a ∈ S.val := by
  obtain ⟨b,hab|hba⟩ := ha
  · obtain ⟨i,_,_,rfl,_⟩ := qc.mp hab
    exact qC S i
  · obtain ⟨_,j,_,_,rfl⟩ := qc.mp hba
    exact qC S j

theorem z4 {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges (m+2)} (hc : qa E) : ConnectedOnSupport (qq S E) := by
  intro a b ha hb
  rw [← q7 S (qr ha), ← q7 S (qr hb)]
  apply Relation.ReflTransGen.lift (q9 S) _ _ _ (hc (qi S a) (qi S b))
  intro i j h
  rcases h with h | h
  · exact Or.inl (qc.mpr ⟨i,j,h,rfl,rfl⟩)
  · exact Or.inr (qc.mpr ⟨j,i,h,rfl,rfl⟩)

theorem qn {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges (m+2)} (hc : qa E) : vertices (qq S E) = S.val := by
  ext a
  rw [qf]
  constructor
  · exact qr
  · intro ha
    let i := qi S a
    have hii : q9 S i = a := q7 S ha
    obtain ⟨j,h⟩ := ql hc (a := i) (b := if i = 0 then 1 else 0)
      (by split <;> simp_all)
    refine ⟨q9 S j,?_⟩
    rcases h with h | h
    · exact Or.inl (qc.mpr ⟨i,j,h,hii,rfl⟩)
    · exact Or.inr (qc.mpr ⟨j,i,h,rfl,hii⟩)

noncomputable def qv {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (E : Edges n) :
    Edges (m+2) :=
  Finset.univ.filter fun ij => (q9 S ij.1,q9 S ij.2) ∈ E

@[simp] theorem qp {n m : ℕ} {S : Set.powersetCard (Fin n) (m+2)} {E : Edges n}
    {i j : Fin (m+2)} : (i,j) ∈ qv S E ↔ (q9 S i,q9 S j) ∈ E := by
  simp [qv]

theorem ze {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges n} (h : Allowed E) : Allowed (qv S E) := by
  constructor
  · intro i j hij
    exact (q9 S).lt_iff_lt.mp (h.1 _ _ (qp.mp hij))
  · intro i j k l hij hkl hik hkj
    apply (q9 S).injective
    exact h.2 _ _ _ _ (qp.mp hij) (qp.mp hkl)
      ((q9 S).lt_iff_lt.mpr hik) ((q9 S).lt_iff_lt.mpr hkj)

theorem z5 {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges n} (hs : vertices E = S.val) (hc : ConnectedOnSupport E) :
    qa (qv S E) := by
  intro i j
  have hw := hc (q9 S i) (q9 S j)
    (qf.mp (by rw [hs]; exact qC S i)) (qf.mp (by rw [hs]; exact qC S j))
  have hmap (a b : Fin n) (h : Adj E a b) : Adj (qv S E) (qi S a) (qi S b) := by
    have ha : a ∈ S.val := by
      rw [← hs]
      exact qf.mpr ⟨b,h⟩
    have hb : b ∈ S.val := by
      rw [← hs]
      exact qf.mpr ⟨a,Or.symm h⟩
    simpa only [Adj, qp, q7 S ha, q7 S hb] using h
  have hmapped : Relation.ReflTransGen (Adj (qv S E))
      (qi S (q9 S i)) (qi S (q9 S j)) :=
    Relation.ReflTransGen.lift (qi S) hmap _ _ hw
  simpa using hmapped

theorem zj {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges n} (hs : vertices E = S.val) :
    qq S (qv S E) = E := by
  ext ⟨a,b⟩
  rw [qc]
  constructor
  · rintro ⟨i,j,hij,rfl,rfl⟩
    exact qp.mp hij
  · intro hab
    have ha : a ∈ S.val := hs ▸ qf.mpr (z0 hab)
    have hb : b ∈ S.val := hs ▸ qf.mpr (qT hab)
    refine ⟨qi S a,qi S b,?_,q7 S ha,q7 S hb⟩
    simpa only [qp,q7 S ha,q7 S hb] using hab

theorem zk {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    (E : Edges (m+2)) : qv S (qq S E) = E := by
  ext ⟨i,j⟩
  rw [qp,qc]
  constructor
  · rintro ⟨i',j',h,i'e,j'e⟩
    simpa [(q9 S).injective i'e,(q9 S).injective j'e] using h
  · exact fun h => ⟨i,j,h,rfl,rfl⟩

abbrev qX (n : ℕ) :=
  Unit ⊕ (Σ m : Fin (n+1), Set.powersetCard (Fin (n+2)) (m.val+2) × q6 (m.val+2))

def z7 (n : ℕ) : SupportGraphs n :=
  ⟨∅,⟨by simp [Allowed], by simp [ConnectedOnSupport, Incident, Adj]⟩⟩

def qx (n : ℕ) : qX n → SupportGraphs (n+2)
  | Sum.inl _ => z7 (n+2)
  | Sum.inr ⟨_,S,e⟩ => ⟨qq S e.1, zd S e.2.1, z4 S e.2.2⟩

@[simp] theorem zq (n : ℕ) : vertices (∅ : Edges n) = ∅ := by
  ext a
  simp [Incident,Adj]

theorem qE (n : ℕ) : Function.Surjective (qx n) := by
  intro e
  by_cases he : e.1 = ∅
  · exact ⟨Sum.inl (), Subtype.ext he.symm⟩
  have hc := qS e.2.1 (Finset.nonempty_iff_ne_empty.mpr he)
  have hupper : (vertices e.1).card ≤ n+2 := by simpa using Finset.card_le_univ (vertices e.1)
  let m : Fin (n+1) := ⟨(vertices e.1).card-2, by omega⟩
  let S : Set.powersetCard (Fin (n+2)) (m.val+2) :=
    ⟨vertices e.1, by
      change (vertices e.1).card = (vertices e.1).card-2+2
      omega⟩
  let covered : q6 (m.val+2) := ⟨qv S e.1,
    ze S e.2.1, z5 S rfl e.2.2⟩
  exact ⟨Sum.inr ⟨m,S,covered⟩, Subtype.ext (zj S rfl)⟩

theorem qI (n : ℕ) : Function.Injective (qx n) := by
  intro x y h
  rcases x with ⟨⟩ | ⟨m,S,e⟩ <;> rcases y with ⟨⟩ | ⟨k,T,f⟩
  · rfl
  · have hh : (∅ : Edges (n+2)) = qq T f.1 := congrArg Subtype.val h
    have he : (∅ : Finset (Fin (n+2))) = T.val := by
      have := congrArg vertices hh
      simpa [qn T f.2.2] using this
    have hzero : (0 : ℕ) = k.val + 2 := by simpa [T.prop] using congrArg Finset.card he
    omega
  · have hh : qq S e.1 = (∅ : Edges (n+2)) := congrArg Subtype.val h
    have he : S.val = (∅ : Finset (Fin (n+2))) := by
      have := congrArg vertices hh
      simpa [qn S e.2.2] using this
    have hzero : m.val + 2 = (0 : ℕ) := by simpa [S.prop] using congrArg Finset.card he
    omega
  · have hh : qq S e.1 = qq T f.1 := congrArg Subtype.val h
    have hv : S.val = T.val := by
      have := congrArg vertices hh
      simpa [qn S e.2.2,qn T f.2.2] using this
    have hmk : m = k := by
      apply Fin.ext
      have heq : m.val+2=k.val+2 := by simpa [S.prop,T.prop] using congrArg Finset.card hv
      omega
    subst k
    have hST : S = T := Subtype.ext hv
    subst T
    have hef : e = f := by
      apply Subtype.ext
      simpa only [zk] using congrArg (qv S) hh
    subst f
    rfl

noncomputable def zm (n : ℕ) : qX n ≃ SupportGraphs (n+2) :=
  Equiv.ofBijective (qx n) ⟨qI n, qE n⟩

/-- Wiseman's exact conjectured correspondence with A052161. -/
theorem zr (n : ℕ) : Count (n+2) = Target n + 1 := by
  unfold Count
  rw [← Fintype.card_congr (zm n)]
  simp only [qX, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_prod]
  have hcard (m : ℕ) : Fintype.card (Set.powersetCard (Fin (n+2)) (m+2)) =
      (n+2).choose (m+2) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Set.powersetCard.card (Fin (n+2)) (m+2)
  simp only [hcard, zf]
  rw [Fin.sum_univ_eq_sum_range (fun m => (n+2).choose (m+2) * qm (m+1))]
  rw [Finset.sum_range_succ']
  simp only [zero_add, qm, mul_one]
  have h : ((n+2).choose 2) +
      (∑ m ∈ Finset.range n, (n+2).choose (m+3) * (4 * 3^m)) = Target n := by
    simpa only [qm] using z2 n
  simp only [show ∀ k : ℕ, k+1+2=k+3 by omega]
  omega

end W3

theorem OMA.solution : type_of% @OMA.S_oeis_a326294.main := by
  exact W3.zr
