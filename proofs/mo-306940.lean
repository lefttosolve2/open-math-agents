import OMAStatements.S_mo_306940

namespace BraidAux

open OMA.S_mo_306940
open scoped BigOperators Topology
open Filter

lemma mul_nonzero {a b : analyticRing} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have ⟨x, hx⟩ : ∃ x, a.val x ≠ 0 := by
    by_contra! h'
    exact ha (Subtype.ext (funext h'))
  have hnear : ∀ᶠ y in 𝓝 x, a.val y ≠ 0 :=
    (a.property x).continuousAt.eventually_ne hx
  have hbnear : b.val =ᶠ[𝓝 x] 0 := by
    filter_upwards [hnear] with y hy
    have hy' : a.val y * b.val y = 0 := congrFun (congrArg Subtype.val h) y
    exact (mul_eq_zero.mp hy').resolve_left hy
  exact hb (Subtype.ext (AnalyticOnNhd.eq_of_eventuallyEq
    (fun y _ => b.property y) (fun _ _ => analyticAt_const) hbnear))

@[local simp] lemma term_zero_left (i j : ℕ) (b : analyticRing) :
    term i j 0 b = 0 := by simp [term]

@[local simp] lemma term_zero_right (i j : ℕ) (a : analyticRing) :
    term i j a 0 = 0 := by simp [term]

@[local simp] lemma term_add_left (i j : ℕ) (a a' b : analyticRing) :
    term i j (a + a') b = term i j a b + term i j a' b := by
  simp [term, add_mul, smul_add, Finsupp.single_add, Finset.sum_add_distrib]

@[local simp] lemma term_add_right (i j : ℕ) (a b b' : analyticRing) :
    term i j a (b + b') = term i j a b + term i j a b' := by
  simp [term, mul_add, smul_add, Finsupp.single_add, Finset.sum_add_distrib]

lemma comp_add_left (A A' B : Op) : comp (A + A') B = comp A B + comp A' B := by
  unfold comp
  apply Finsupp.sum_add_index'
  · intro i
    simp [Finsupp.sum]
  · intro i a a'
    simp [Finsupp.sum, Finset.sum_add_distrib]

lemma comp_add_right (A B B' : Op) : comp A (B + B') = comp A B + comp A B' := by
  unfold comp
  have he (i : ℕ) (a : analyticRing) :
      (B + B').sum (fun j b => term i j a b) =
        B.sum (fun j b => term i j a b) + B'.sum (fun j b => term i j a b) :=
    Finsupp.sum_add_index' (fun _ => term_zero_right _ _ _) (fun _ _ _ => term_add_right _ _ _ _ _)
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => he i (A i)

def Bounded (A : Op) (m : ℕ) : Prop := ∀ k, m < k → A k = 0

lemma support_le {A : Op} {m i : ℕ} (h : Bounded A m) (hi : i ∈ A.support) : i ≤ m :=
  le_of_not_gt fun hlt => Finsupp.mem_support_iff.mp hi (h _ hlt)

lemma term_at (i j k : ℕ) (a b : analyticRing) (h : i + j ≤ k) :
    term i j a b k = if i + j = k then a * b else 0 := by
  classical
  rw [term, Finsupp.finsetSum_apply, Finset.sum_eq_single 0]
  · by_cases he : i + j = k <;> simp [he]
  · intro l hl hne
    have hl' := Finset.mem_range.mp hl
    have hlt : i + j - l ≠ k := by omega
    simp [hlt]
  · simp

lemma comp_at {A B : Op} {m n k : ℕ} (hA : Bounded A m) (hB : Bounded B n)
    (hk : m + n ≤ k) :
    comp A B k = if m + n = k then A m * B n else 0 := by
  classical
  simp only [comp, Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases heq : m + n = k
  · subst k
    rw [if_pos rfl, Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single n]
      · rw [term_at _ _ _ _ _ le_rfl, if_pos rfl]
      · intro j hj hjn
        have hjle := support_le hB hj
        rw [term_at _ _ _ _ _ (by omega), if_neg (by omega)]
      · intro hn
        have hzero := Finsupp.notMem_support_iff.mp hn
        simp [hzero]
    · intro i hi him
      have hile := support_le hA hi
      apply Finset.sum_eq_zero
      intro j hj
      have hjle := support_le hB hj
      rw [term_at _ _ _ _ _ (by omega), if_neg (by omega)]
    · intro hm
      have hzero := Finsupp.notMem_support_iff.mp hm
      simp [hzero]
  · rw [if_neg heq]
    apply Finset.sum_eq_zero
    intro i hi
    have hile := support_le hA hi
    apply Finset.sum_eq_zero
    intro j hj
    have hjle := support_le hB hj
    rw [term_at _ _ _ _ _ (by omega), if_neg (by omega)]

lemma bounded_comp {A B : Op} {m n : ℕ} (hA : Bounded A m) (hB : Bounded B n) :
    Bounded (comp A B) (m + n) := by
  intro k hk
  rw [comp_at hA hB hk.le, if_neg hk.ne]

lemma order_bound (A : Op) : Bounded A (order A) := by
  intro k hk
  by_contra hn
  exact hk.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn))

lemma order_mem {A : Op} (h : A ≠ 0) : A (order A) ≠ 0 := by
  apply Finsupp.mem_support_iff.mp
  simpa [order] using
    (Finset.sup_mem_of_nonempty (f := id)
      (show A.support.Nonempty by simpa [Finset.nonempty_iff_ne_empty] using h))

lemma triple_at {A B C : Op} {m n p k : ℕ}
    (hA : Bounded A m) (hB : Bounded B n) (hC : Bounded C p) (hk : m + (n + p) ≤ k) :
    comp A (comp B C) k = if m + (n + p) = k then A m * (B n * C p) else 0 := by
  rw [comp_at hA (bounded_comp hB hC) hk, comp_at hB hC le_rfl, if_pos rfl]

lemma no_distinct_braid (A B : Op) (ha : 1 ≤ order A) (hb : 1 ≤ order B)
    (hne : A ≠ B) (h : comp A (comp B A) = comp B (comp A B)) : False := by
  have hA := order_bound A
  have hB := order_bound B
  have hnA : A (order A) ≠ 0 := order_mem (by intro e; simp [e, order] at ha)
  have hnB : B (order B) ≠ 0 := order_mem (by intro e; simp [e, order] at hb)
  have hm : order A = order B := by
    rcases lt_trichotomy (order A) (order B) with hlt | he | hgt
    · have heval := congrArg (fun C : Op => C (order B + (order A + order B))) h
      rw [triple_at hA hB hA (by omega), triple_at hB hA hB le_rfl,
        if_neg (by omega), if_pos rfl] at heval
      exact (mul_nonzero hnB (mul_nonzero hnA hnB) heval.symm).elim
    · exact he
    · have heval := congrArg (fun C : Op => C (order A + (order B + order A))) h
      rw [triple_at hA hB hA le_rfl, triple_at hB hA hB (by omega),
        if_pos rfl, if_neg (by omega)] at heval
      exact (mul_nonzero hnA (mul_nonzero hnB hnA) heval).elim
  let m := order B
  change order A = m at hm
  rw [hm] at hA hnA
  change Bounded B m at hB
  change B m ≠ 0 at hnB
  have htop : A m = B m := by
    have heval := congrArg (fun C : Op => C (m + (m + m))) h
    change comp A (comp B A) _ = comp B (comp A B) _ at heval
    rw [triple_at hA hB hA le_rfl, triple_at hB hA hB le_rfl] at heval
    simp only [if_true] at heval
    by_contra hne'
    apply mul_nonzero hnA (mul_nonzero hnB (sub_ne_zero.mpr hne'))
    linear_combination heval
  let E := A - B
  have hE : Bounded E (order E) := order_bound E
  have hnE : E (order E) ≠ 0 := order_mem (sub_ne_zero.mpr hne)
  have hlt : order E < m := by
    by_contra! hge
    apply hnE
    change (A - B) (order E) = 0
    rw [Finsupp.sub_apply]
    rcases hge.eq_or_lt with he | hl
    · rw [← he, htop, sub_self]
    · rw [hA _ hl, hB _ hl, sub_self]
  have hsum : A = B + E := by simp [E, add_sub_cancel]
  simp only [hsum, comp_add_left, comp_add_right] at h
  have heval := congrArg (fun C : Op => C (m + (m + order E))) h
  simp only [Finsupp.add_apply] at heval
  have h1 := triple_at hB hB hE (k := m + (m + order E)) le_rfl
  have h2 := triple_at hE hB hB (k := m + (m + order E)) (by omega)
  have h3 := triple_at hE hB hE (k := m + (m + order E)) (by omega)
  have h4 := triple_at hB hE hB (k := m + (m + order E)) (by omega)
  simp only [if_true, if_pos (show order E + (m + m) = m + (m + order E) by omega),
    if_neg (show order E + (m + order E) ≠ m + (m + order E) by omega),
    if_pos (show m + (order E + m) = m + (m + order E) by omega)] at h1 h2 h3 h4
  rw [h1, h2, h3, h4] at heval
  apply mul_nonzero hnB (mul_nonzero hnB hnE)
  linear_combination heval

end BraidAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306940.main) := by
  rintro ⟨A, B, ha, hb, hne, h⟩
  exact BraidAux.no_distinct_braid A B ha hb hne h
