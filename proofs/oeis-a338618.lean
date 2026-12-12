import OMAStatements.S_oeis_a338618


namespace A338618Proof

open OMA.S_oeis_a338618

private def q7 (x y : ℕ+) : Prop :=
  1 < Nat.gcd (x : ℕ) (y : ℕ)

private def good (x y z : ℕ+) : Prop :=
  q7 x y ∨ q7 x z ∨ q7 y z

private theorem q5 {x y : ℕ+} {d : ℕ} (hd : 1 < d)
    (hx : d ∣ (x : ℕ)) (hy : d ∣ (y : ℕ)) : q7 x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ x.pos) (Nat.dvd_gcd hx hy))

private def total (l : List ℕ+) : ℕ := (l.map PNat.val).sum

private theorem qm {l : List ℕ+} {x : ℕ+} (h : x ∈ l) : (x : ℕ) ≤ total l :=
  List.le_sum_of_mem (List.mem_map_of_mem h)
private theorem q9 (l : List ℕ+) (x : ℕ+) : (total l).succPNat * x ∉ l := by
  intro h
  have hs := qm h
  change (total l + 1) * (x : ℕ) ≤ total l at hs
  have hh : total l + 1 ≤ (total l + 1) * (x : ℕ) := by
    simpa using Nat.mul_le_mul_left (total l + 1) x.pos
  omega

private def qc (l : List ℕ+) (z : ℕ+) : Prop :=
  z ∉ l ∧
    match l with
    | y :: x :: _ => good x y z
    | _ => True

private theorem qg {l : List ℕ+} (hn : l.Nodup) : ∃ z, qc l z := by
  rcases l with _ | ⟨y, _ | ⟨x, tail⟩⟩
  · exact ⟨1, by simp [qc]⟩
  · exact ⟨_, q9 [y] y, trivial⟩
  let l := y :: x :: tail
  have common (u : ℕ+) (hu : 1 < (u : ℕ)) : q7 u ((total l).succPNat * u) :=
    q5 hu (dvd_refl _) (dvd_mul_left _ _)
  by_cases hx : 1 < (x : ℕ)
  · exact ⟨_, q9 l x, Or.inr (Or.inl (common x hx))⟩
  · have hyx : y ≠ x := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    have hy : 1 < (y : ℕ) := by
      have hxPos := x.pos
      have hyPos := y.pos
      by_contra! h
      exact hyx (Subtype.ext (by omega : (y : ℕ) = (x : ℕ)))
    exact ⟨_, q9 l y, Or.inr (Or.inr (common y hy))⟩
private noncomputable def q8 (l : List ℕ+) : ℕ+ := by
  classical
  exact if h : l.Nodup then PNat.find (qg h) else 1

private theorem q3 {l : List ℕ+} (h : l.Nodup) :
    qc l (q8 l) ∧ ∀ x, qc l x → q8 l ≤ x := by
  classical
  rw [q8, dif_pos h]
  exact ⟨PNat.find_spec _, fun _ hx => PNat.find_min' _ hx⟩

private noncomputable def q0 : ℕ → List ℕ+
  | 0 => []
  | n + 1 => q8 (q0 n) :: q0 n

private noncomputable def seq (n : ℕ) : ℕ+ := q8 (q0 n)

private theorem q2 (n : ℕ) : (q0 n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
      exact List.nodup_cons.mpr ⟨(q3 ih).1.1, ih⟩

private theorem q6 {x : ℕ+} {n : ℕ} : x ∈ q0 n ↔ ∃ i < n, seq i = x := by
  induction n with
  | zero => simp [q0]
  | succ n ih =>
      change x ∈ seq n :: q0 n ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n, by omega, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, he⟩
        rcases lt_or_eq_of_le (show i ≤ n by omega) with hh | rfl
        · exact Or.inr ⟨i, hh, he⟩
        · exact Or.inl he.symm

private theorem q1 {i j : ℕ} (h : i < j) : seq i ≠ seq j := by
  intro he
  exact (q3 (q2 j)).1.1 (q6.mpr ⟨i, h, he⟩)

private theorem qa : Function.Injective seq := by
  intro i j h
  rcases lt_trichotomy i j with hl | he | hg
  · exact (q1 hl h).elim
  · exact he
  · exact (q1 hg h.symm).elim

private theorem ql : seq 0 = 1 :=
  le_antisymm ((q3 (q2 0)).2 1 (by simp [q0, qc])) one_le

private theorem qi (n : ℕ) : good (seq n) (seq (n + 1)) (seq (n + 2)) :=
  (q3 (q2 (n + 2))).1.2

private theorem qe (n : ℕ) (x : ℕ+) (fresh : ∀ i < n + 2, seq i ≠ x)
    (hx : good (seq n) (seq (n + 1)) x) : seq (n + 2) ≤ x := by
  apply (q3 (q2 (n + 2))).2
  exact ⟨fun hm => let ⟨i, hi, h⟩ := q6.mp hm; fresh i hi h, hx⟩

private theorem qj (B : ℕ) : ∃ N : ℕ, ∀ i, N ≤ i → B < (seq i : ℕ) := by
  have hinj : Function.Injective (fun i => (seq i : ℕ)) :=
    fun _ _ h => qa (Subtype.ext h)
  exact Filter.eventually_atTop.mp (hinj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop B))
private theorem qb {v M : ℕ} (hv : 0 < v) (hM : M * M < v)
    (hComp : ¬v.Prime) (hOne : v ≠ 1) :
    ∃ q : ℕ, 1 < q ∧ q ∣ v ∧ M * q < v := by
  let q := v.minFac
  have hp : q.Prime := Nat.minFac_prime hOne
  have hs : q * q ≤ v := by simpa [pow_two, q] using Nat.minFac_sq_le_self hv hComp
  refine ⟨q, hp.one_lt, Nat.minFac_dvd _, ?_⟩
  rcases le_or_gt q M with h | h
  · exact (Nat.mul_le_mul_left M h).trans_lt hM
  · exact (Nat.mul_lt_mul_of_pos_right h hp.pos).trans_le hs

private theorem qf : Function.Surjective seq := by
  intro m
  by_contra hmiss
  have missing (i : ℕ) : seq i ≠ m := fun h => hmiss ⟨i, h⟩
  have hm : 1 < (m : ℕ) := by
    have h1 : m ≠ 1 := fun h => missing 0 (ql.trans h.symm)
    exact show (1 : ℕ+) < m from lt_of_le_of_ne one_le h1.symm
  obtain ⟨N, hN⟩ := qj (m : ℕ)
  have no_adjacent (i : ℕ) (hi : N ≤ i) : ¬q7 (seq i) (seq (i + 1)) := by
    intro hs
    exact (not_le_of_gt (hN (i + 2) (by omega))) (qe i m (fun j _ => missing j) (Or.inl hs))
  have no_shared_m (i : ℕ) (hi : N ≤ i) : ¬q7 (seq i) m := by
    intro hs
    exact (not_le_of_gt (hN (i + 2) (by omega)))
      (qe i m (fun j _ => missing j) (Or.inr (Or.inl hs)))
  have two_back (i : ℕ) (hi : N ≤ i) : q7 (seq i) (seq (i + 2)) := by
    rcases qi i with h | h | h
    · exact (no_adjacent i hi h).elim
    · exact h
    · exact (no_adjacent (i + 1) (by omega) h).elim
  have grows (i : ℕ) (hi : N + 2 ≤ i) : seq i < seq (i + 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    exact lt_of_le_of_ne (qe j (seq (j + 3)) (fun k hk => q1 (by omega))
      (Or.inr (Or.inr (two_back (j + 1) (by omega))))) (q1 (by omega))
  let M := (total (q0 N)).succPNat * m
  obtain ⟨I, hI⟩ := qj ((M : ℕ) * M + 1)
  let T := max (N + 2) I
  have late_prime (i : ℕ) (hi : T ≤ i) : (seq i : ℕ).Prime := by
    have hiN : N + 2 ≤ i := (le_max_left _ _).trans hi
    have hBig := hI i ((le_max_right _ _).trans hi)
    by_contra hn
    obtain ⟨q, hq, hqDvd, hsmall⟩ :=
      qb (seq i).pos (show (M : ℕ) * M < (seq i : ℕ) by omega) hn (by omega)
    let p : ℕ+ := ⟨q, by omega⟩
    let w := M * p
    have hd : (m : ℕ) ∣ (w : ℕ) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have fresh (j : ℕ) : seq j ≠ w := by
      intro he
      by_cases hj : N ≤ j
      · exact no_shared_m j hj (q5 hm (he ▸ hd) (dvd_refl _))
      · exact q9 (q0 N) (m * p) (by
          simpa [he, w, M, mul_assoc] using
            (q6.mpr ⟨j, by omega, rfl⟩ : seq j ∈ q0 N))
    have hg : good (seq i) (seq (i + 1)) w :=
      Or.inr (Or.inl (q5 hq hqDvd (dvd_mul_left _ _)))
    have hmin : seq (i + 2) ≤ w := qe i w (fun j _ => fresh j) hg
    exact (not_le_of_gt (show w < seq (i + 2) from
      (show w < seq i from hsmall).trans ((grows i hiN).trans (grows (i + 1) (by omega))))) hmin
  have hcop : Nat.Coprime (seq T : ℕ) (seq (T + 2) : ℕ) :=
    (Nat.coprime_primes (late_prime T le_rfl) (late_prime (T + 2) (by omega))).mpr
      (fun he => q1 (by omega) (Subtype.ext he))
  have hs := two_back T (show N ≤ T from (by omega : N ≤ N + 2).trans (le_max_left _ _))
  exact (not_lt_of_ge (le_of_eq hcop)) hs

private theorem qd (b : ℕ → ℕ+) (hb : Function.Injective b)
    (hg : ∀ i, good (b i) (b (i + 1)) (b (i + 2)))
    (n : ℕ) (hprev : ∀ j < n, seq j = b j) : seq n ≤ b n := by
  have fresh : (b n) ∉ q0 n := by
    intro hm
    obtain ⟨j, hj, he⟩ := q6.mp hm
    exact (ne_of_lt hj) (hb ((hprev j hj).symm.trans he))
  apply (q3 (q2 n)).2
  refine ⟨fresh, ?_⟩
  rcases n with _ | _ | i
  · trivial
  · trivial
  · change good (seq i) (seq (i + 1)) (b (i + 2))
    rw [hprev i (by omega), hprev (i + 1) (by omega)]
    exact hg i

private theorem qh (i : ℕ+) : (i + 1).natPred = i.natPred + 1 := by
  rw [PNat.add_one, Nat.natPred_succPNat, PNat.natPred_add_one]

private theorem q4 (i : ℕ) : i.succPNat + 1 = (i + 1).succPNat := rfl

private theorem qk (b : ℕ+ → ℕ+) (hb : Admissible b) (n : ℕ) :
    good (b n.succPNat) (b (n + 1).succPNat) (b (n + 2).succPNat) := by
  have hh := hb.2 n.succPNat
  change good (b n.succPNat) (b (n.succPNat + 1)) (b (n.succPNat + 2)) at hh
  rw [show n.succPNat + 2 = (n.succPNat + 1) + 1 by rfl,
    q4, q4] at hh
  exact hh

end A338618Proof

open A338618Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a338618.main := by
  let a : ℕ+ → ℕ+ := fun i => seq i.natPred
  refine ⟨a, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact qa.comp PNat.natPred_injective
  · intro i
    change good (seq i.natPred) (seq (i + 1).natPred) (seq (i + 2).natPred)
    simp only [show i + 2 = (i + 1) + 1 by rfl, qh]
    exact qi _
  · intro b hb
    apply le_of_not_gt
    intro h
    obtain ⟨i, hp, hlt⟩ := (show Pi.Lex (· < ·) (· < ·) b a from h)
    have hle := qd (fun j => b j.succPNat)
      (hb.1.comp Nat.succPNat_injective) (qk b hb) i.natPred (fun j hj => by
        have hj' : j.succPNat < i := by
          rwa [← PNat.natPred_lt_natPred, Nat.natPred_succPNat]
        simpa [a] using (hp j.succPNat hj').symm)
    exact (not_lt_of_ge (by simpa [a] using hle)) hlt
  · intro x
    obtain ⟨i, hi⟩ := qf x
    exact ⟨i.succPNat, by simpa [a] using hi⟩
