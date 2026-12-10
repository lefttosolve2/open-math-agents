import OMAStatements.S_oeis_a187173

namespace OMA.A187173

open OMA.S_oeis_a187173

def Fits (n : ℕ) (u v z : ℤ) : Prop :=
  0 ≤ z ∧ z < n ∧ 0 ≤ z + u ∧ z + u < n ∧ 0 ≤ z + v ∧ z + v < n

def width (u v : ℤ) : ℕ := (max 0 (max u v) - min 0 (min u v)).toNat

abbrev q0 := {ij : Fin 4 × Fin 4 // steps ij.1 + steps ij.2 ≠ 0}

abbrev q1 (n : ℕ) (d : q0) :=
  {x : ℤ // Fits n (steps d.1.1).1 (steps d.1.1 + steps d.1.2).1 x} ×
    {y : ℤ // Fits n (steps d.1.1).2 (steps d.1.1 + steps d.1.2).2 y}

end OMA.A187173

namespace OMA.A187173

theorem q2 (n : ℕ) (u v z : ℤ) :
    Fits n u v z ↔ -(min 0 (min u v)) ≤ z ∧ z < (n : ℤ) - max 0 (max u v) := by
  simp only [Fits, min_def, max_def]
  split_ifs <;> omega

def q3 (n : ℕ) (u v : ℤ) : {z : ℤ // Fits n u v z} ≃ Fin (n - width u v) := by
  let lo := min 0 (min u v)
  let hi := max 0 (max u v)
  have hl : lo ≤ 0 := min_le_left _ _
  have hh : 0 ≤ hi := le_max_left _ _
  have bounds (z : ℤ) : Fits n u v z ↔ -lo ≤ z ∧ z < (n : ℤ) - hi := q2 n u v z
  change {z : ℤ // Fits n u v z} ≃ Fin (n - (hi - lo).toNat)
  refine {
    toFun := fun z => ⟨(z.val + lo).toNat, ?_⟩
    invFun := fun i => ⟨(i.val : ℤ) - lo, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have hb := (bounds z.val).mp z.property
    omega
  · apply (bounds _).mpr
    have hb := i.isLt
    omega
  · intro z
    apply Subtype.ext
    have hb := (bounds z.val).mp z.property
    change ((z.val + lo).toNat : ℤ) - lo = z.val
    omega
  · intro i
    apply Fin.ext
    change ((i.val : ℤ) - lo + lo).toNat = i.val
    simp

end OMA.A187173

namespace OMA.A187173

open OMA.S_oeis_a187173

private def q4 {n : ℕ} (q : Fin n × Fin n) : ℤ × ℤ := (q.1, q.2)

private theorem q5 {n : ℕ} : Function.Injective (@q4 n) := by
  intro a b h
  exact Prod.ext (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.fst h)))
    (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.snd h)))

private theorem q6 {n : ℕ} (p : Fin 3 → Fin n × Fin n) :
    delta p 0 + delta p 1 = q4 (p 2) - q4 (p 0) := by
  change (q4 (p 1) - q4 (p 0)) + (q4 (p 2) - q4 (p 1)) = _
  abel

private theorem q7 {n : ℕ} (p : Fin 3 → Fin n × Fin n) :
    Function.Injective p ↔ delta p 0 ≠ 0 ∧ delta p 1 ≠ 0 ∧ delta p 0 + delta p 1 ≠ 0 := by
  rw [q6]
  change Function.Injective p ↔ q4 (p 1) - q4 (p 0) ≠ 0 ∧
    q4 (p 2) - q4 (p 1) ≠ 0 ∧ q4 (p 2) - q4 (p 0) ≠ 0
  simp only [sub_ne_zero, ne_eq, q5.eq_iff]
  constructor
  · intro h
    exact ⟨fun e => (by decide : (1 : Fin 3) ≠ 0) (h e),
      fun e => (by decide : (2 : Fin 3) ≠ 1) (h e), fun e => (by decide : (2 : Fin 3) ≠ 0) (h e)⟩
  · rintro ⟨h10, h21, h20⟩ i j he
    fin_cases i <;> fin_cases j <;> tauto

private theorem q8 : Function.Injective steps := by decide
private theorem q9 (d : Fin 4) : steps d ≠ 0 := by fin_cases d <;> decide
private theorem qa (d : Fin 4) : IsStep (steps d) := by fin_cases d <;> simp [IsStep]
private theorem qb {u : ℤ × ℤ} (h : IsStep u) : ∃ d, u = steps d := by
  rcases h with h | h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]

private def coord {n : ℕ} (z : ℤ) (h : 0 ≤ z ∧ z < n) : Fin n := ⟨z.toNat, by omega⟩
private theorem qc {n : ℕ} (z : ℤ) (h : 0 ≤ z ∧ z < n) : ((coord z h : ℕ) : ℤ) = z :=
  Int.toNat_of_nonneg h.1

private def along {n : ℕ} {u v : ℤ} (s : {z : ℤ // Fits n u v z}) : Fin 3 → Fin n :=
  ![coord s.1 ⟨s.2.1, s.2.2.1⟩, coord (s.1 + u) ⟨s.2.2.2.1, s.2.2.2.2.1⟩,
    coord (s.1 + v) s.2.2.2.2.2]

private def qd {n : ℕ} (s : (d : q0) × q1 n d) (i : Fin 3) : Fin n × Fin n :=
  (along s.2.1 i, along s.2.2 i)

private theorem qe {n : ℕ} (s : (d : q0) × q1 n d) :
    q4 (qd s 0) = (s.2.1.1, s.2.2.1) := by
  exact Prod.ext (qc _ ⟨s.2.1.2.1, s.2.1.2.2.1⟩) (qc _ ⟨s.2.2.2.1, s.2.2.2.2.1⟩)

private theorem qf {n : ℕ} (s : (d : q0) × q1 n d) :
    q4 (qd s 1) = (s.2.1.1, s.2.2.1) + steps s.1.1.1 := by
  exact Prod.ext (qc _ ⟨s.2.1.2.2.2.1, s.2.1.2.2.2.2.1⟩) (qc _ ⟨s.2.2.2.2.2.1, s.2.2.2.2.2.2.1⟩)

private theorem qg {n : ℕ} (s : (d : q0) × q1 n d) :
    q4 (qd s 2) = (s.2.1.1, s.2.2.1) + (steps s.1.1.1 + steps s.1.1.2) := by
  exact Prod.ext (qc _ s.2.1.2.2.2.2.2) (qc _ s.2.2.2.2.2.2.2)

private theorem qh {n : ℕ} (s : (d : q0) × q1 n d) :
    delta (qd s) 0 = steps s.1.1.1 := by
  change q4 (qd s 1) - q4 (qd s 0) = _
  rw [qf, qe]
  abel

private theorem qi {n : ℕ} (s : (d : q0) × q1 n d) :
    delta (qd s) 1 = steps s.1.1.2 := by
  change q4 (qd s 2) - q4 (qd s 1) = _
  rw [qg, qf]
  abel

private def qj {n : ℕ} (s : (d : q0) × q1 n d) : Tour n := by
  refine ⟨qd s, (q7 _).2 ?_, ?_⟩
  · rw [qh, qi]
    exact ⟨q9 _, q9 _, s.1.2⟩
  · intro i
    fin_cases i
    · change IsStep (delta (qd s) 0)
      rw [qh]
      exact qa _
    · change IsStep (delta (qd s) 1)
      rw [qi]
      exact qa _

private theorem qk {n : ℕ} : Function.Injective (@qj n) := by
  rintro ⟨d, s⟩ ⟨e, t⟩ h
  have heq := congrArg Subtype.val h
  change qd ⟨d, s⟩ = qd ⟨e, t⟩ at heq
  have h1 := congrArg (fun p => delta p 0) heq
  have h2 := congrArg (fun p => delta p 1) heq
  simp only [qh, qi] at h1 h2
  have : d = e := Subtype.ext (Prod.ext (q8 h1) (q8 h2))
  subst e
  have h0 := congrArg (fun p => q4 (p 0)) heq
  simp only [qe] at h0
  have : s = t := Prod.ext (Subtype.ext (congrArg Prod.fst h0)) (Subtype.ext (congrArg Prod.snd h0))
  subst t
  rfl

private theorem ql {n : ℕ} (x y z : Fin n) (u v : ℤ)
    (hy : (y : ℤ) = x + u) (hz : (z : ℤ) = x + v) : Fits n u v x := by
  unfold Fits
  rw [← hy, ← hz]
  omega

private theorem qm {n : ℕ} : Function.Surjective (@qj n) := by
  intro ⟨p, inj, moves⟩
  obtain ⟨a, ha⟩ := qb (moves 0)
  obtain ⟨b, hb⟩ := qb (moves 1)
  let d : q0 := ⟨(a,b), by simpa only [← ha, ← hb] using ((q7 p).1 inj).2.2⟩
  have h1 : q4 (p 1) = q4 (p 0) + steps a := by
    change q4 (p 1) - q4 (p 0) = steps a at ha
    rw [← ha]
    abel
  have h2 : q4 (p 2) = q4 (p 0) + (steps a + steps b) := by
    rw [← ha, ← hb, q6]
    abel
  let s : q1 n d :=
    (⟨_, ql (p 0).1 (p 1).1 (p 2).1 _ _ (congrArg Prod.fst h1) (congrArg Prod.fst h2)⟩,
     ⟨_, ql (p 0).2 (p 1).2 (p 2).2 _ _ (congrArg Prod.snd h1) (congrArg Prod.snd h2)⟩)
  refine ⟨⟨d, s⟩, Subtype.ext ?_⟩
  change qd ⟨d, s⟩ = p
  funext i
  apply q5
  fin_cases i
  · exact qe _
  · exact (qf _).trans h1.symm
  · exact (qg _).trans h2.symm

noncomputable def tourEquiv (n : ℕ) : Tour n ≃ ((d : q0) × q1 n d) :=
  (Equiv.ofBijective qj ⟨qk, qm⟩).symm

end OMA.A187173

namespace OMA.A187173

open OMA.S_oeis_a187173

theorem count_from_equiv (n : ℕ) (h : Tour n ≃ ((d : q0) × q1 n d)) :
    a n = 4 * (n - 4) * (n - 2) + 8 * (n - 3) * (n - 2) := by
  let x (d : Fin 4 × Fin 4) := n - width (steps d.1).1 (steps d.1 + steps d.2).1
  let y (d : Fin 4 × Fin 4) := n - width (steps d.1).2 (steps d.1 + steps d.2).2
  let boxes (d : q0) : q1 n d ≃ Fin (x d.val) × Fin (y d.val) :=
    Equiv.prodCongr (q3 n _ _) (q3 n _ _)
  have total (f : Fin 4 × Fin 4 → ℕ) : (∑ d : q0, f d.val) =
      ∑ d : Fin 4 × Fin 4, if steps d.1 + steps d.2 ≠ 0 then f d else 0 := by
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype _ (by simp) f
  rw [a, Nat.card_congr (h.trans (Equiv.sigmaCongrRight boxes)), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [total (fun d => x d * y d), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  norm_num [x, y, steps, width, Prod.ext_iff]
  ring_nf <;> rfl

end OMA.A187173

namespace OMA.A187173

open PowerSeries S_oeis_a187173

lemma identities_of_count
    (ha : ∀ n : ℕ, a n = 4 * (n - 4) * (n - 2) + 8 * (n - 3) * (n - 2)) :
    type_of% @OMA.S_oeis_a187173.main := by
  have hquad (n : ℕ) (hn : 3 < n) :
      (a n : ℤ) = 12 * (n : ℤ) ^ 2 - 64 * (n : ℤ) + 80 := by
    rw [ha]
    push_cast [Nat.cast_sub (show 4 ≤ n by omega), Nat.cast_sub (show 3 ≤ n by omega),
      Nat.cast_sub (show 2 ≤ n by omega)]
    ring
  refine ⟨?_, hquad⟩
  let F := PowerSeries.mk (fun n => (a n : ℤ))
  change F * (1 - X) ^ 3 = _
  have hleft : F * (1 - X) ^ 3 =
      F - C (3 : ℤ) * (F * X ^ 1) + C (3 : ℤ) * (F * X ^ 2) - F * X ^ 3 := by
    norm_num
    ring
  have hright : 4 * X ^ 4 * (4 - X) * (1 + X) =
      C (16 : ℤ) * X ^ 4 + C (12 : ℤ) * X ^ 5 - C (4 : ℤ) * X ^ 6 := by
    norm_num
    ring
  rw [hleft, hright]
  ext n
  simp only [map_add, map_sub, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  by_cases hn : n < 7
  · interval_cases n <;> norm_num [ha]
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega)]
    rw [hquad n (by omega), hquad (n - 1) (by omega), hquad (n - 2) (by omega),
      hquad (n - 3) (by omega)]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega)]
    ring

end OMA.A187173

theorem OMA.solution : type_of% @OMA.S_oeis_a187173.main :=
  OMA.A187173.identities_of_count (fun n => OMA.A187173.count_from_equiv n (OMA.A187173.tourEquiv n))
