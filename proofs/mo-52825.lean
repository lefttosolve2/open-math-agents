import OMAStatements.S_mo_52825
namespace Proof_S_mo_52825

open OMA.S_mo_52825 (l1Dist)

private abbrev Axis := Fin 4
private abbrev Point := Axis → ℤ
private abbrev q0 := Axis → Fin 4

private def q1 : Array Axis :=
  #[
    1, 1, 3, 1, 1, 1, 1, 1, 3, 3, 2, 2, 2, 0, 0, 2,
    2, 2, 1, 1, 0, 2, 1, 3, 3, 0, 0, 3, 2, 0, 2, 2,
    2, 2, 2, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 1, 1,
    1, 1, 2, 3, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    3, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2,
    2, 2, 1, 3, 3, 0, 0, 3, 3, 3, 2, 2, 2, 2, 2, 2,
    1, 2, 2, 2, 2, 2, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 3, 1, 1, 1, 1, 1, 1, 3, 2, 1, 1, 1, 1, 1,
    0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0,
    0, 2, 1, 0, 1, 1, 1, 1, 0, 3, 2, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]

private def q2 (x : q0) : Axis :=
  q1.getD (64 * (x 0).val + 16 * (x 1).val + 4 * (x 2).val + (x 3).val) 0

private def q3 (a b : Fin 4) : ℕ := ((a.val : ℤ) - b.val).natAbs

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma q4 : ∀ x : q0,
    let i := q2 x
    (x i).val ≤ 1 →
    ∀ a : Fin 4, 2 ≤ a.val → ∀ j : Axis, j ≠ i →
    ∀ b : Fin 4, q3 (x i) a + q3 (x j) b ≤ 2 →
      q2 (Function.update (Function.update x i a) j b) ≠ i := by
  decide

private lemma q5 {s : Finset Axis} {d : Axis → ℕ} {i : Axis} (hi : i ∈ s) :
    d i ≤ ∑ j ∈ s, d j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi

private lemma q6 (x y : Point) (i : Axis) :
    (x i - y i).natAbs ≤ l1Dist x y :=
  q5 (d := fun j => (x j - y j).natAbs) (Finset.mem_univ i)

private lemma q7 {x y : Point} {i j : Axis} (hij : j ≠ i)
    (hd : l1Dist x y ≤ 2) (hi : 2 ≤ (x i - y i).natAbs) : x j = y j := by
  let d : Axis → ℕ := fun k => (x k - y k).natAbs
  change (∑ k, d k) ≤ 2 at hd
  change 2 ≤ d i at hi
  have he := Finset.sum_erase_add Finset.univ d (Finset.mem_univ i)
  have hj := q5 (d := d) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
  have hz : d j = 0 := by omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)

private lemma q8 (x y : Point) : l1Dist x y = l1Dist y x := by
  unfold l1Dist
  apply Finset.sum_congr rfl
  intro j _
  exact Int.natAbs_eq_natAbs_iff.mpr (Or.inr (by ring))

private lemma q9 {x y : q0} {i : Axis}
    (hx : q2 x = i) (hy : q2 y = i)
    (hxl : (x i).val ≤ 1) (hyr : 2 ≤ (y i).val)
    (hd : (∑ k, q3 (x k) (y k)) ≤ 2) : False := by
  let d : Axis → ℕ := fun k => q3 (x k) (y k)
  change (∑ k, d k) ≤ 2 at hd
  have hi : 1 ≤ d i := by
    dsimp [d, q3]
    omega
  have he := Finset.sum_erase_add Finset.univ d (Finset.mem_univ i)
  have heq_of_zero : ∀ j, d j = 0 → x j = y j := by
    intro j hj
    apply Fin.ext
    have hz := Int.natAbs_eq_zero.mp hj
    change ((x j).val : ℤ) - (y j).val = 0 at hz
    omega
  have ⟨j, hji, hj⟩ : ∃ j : Axis, j ≠ i ∧ ∀ k, k ≠ i → k ≠ j → x k = y k := by
    by_cases hex : ∃ j, j ≠ i ∧ x j ≠ y j
    · obtain ⟨j, hji, hne⟩ := hex
      have hjm : j ∈ (Finset.univ : Finset Axis).erase i := by simp [hji]
      have hp : 1 ≤ d j := by
        by_contra! h
        exact hne (heq_of_zero j (by omega))
      have he' := Finset.sum_erase_add (Finset.univ.erase i) d hjm
      refine ⟨j, hji, fun k hki hkj => heq_of_zero k ?_⟩
      have hk := q5 (d := d)
        (show k ∈ ((Finset.univ : Finset Axis).erase i).erase j by simp [hki, hkj])
      omega
    · push Not at hex
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj, fun k hk _ => hex k hk⟩
  have hjm : j ∈ (Finset.univ : Finset Axis).erase i := by simp [hji]
  have hbudget : q3 (x i) (y i) + q3 (x j) (y j) ≤ 2 := by
    change d i + d j ≤ 2
    have hjle := q5 (d := d) hjm
    omega
  have hy_update : Function.update (Function.update x i (y i)) j (y j) = y := by
    funext k
    by_cases hkj : k = j
    · subst k
      simp
    by_cases hki : k = i
    · subst k
      simp [Function.update_of_ne hkj]
    rw [Function.update_of_ne hkj, Function.update_of_ne hki, hj k hki hkj]
  have hc := q4 x
  dsimp only at hc
  rw [hx] at hc
  apply hc hxl (y i) hyr j hji (y j) hbudget
  exact (congrArg q2 hy_update).trans hy

private def qa (i : Axis) : ℤ := 6 * (i.val : ℤ)

private def qb (i : Axis) (z : ℤ) : Prop :=
  qa i ≤ z % 24 ∧ z % 24 ≤ qa i + 3

private def qc (i : Axis) (z : ℤ) : Prop :=
  z % 24 = qa i + 1 ∨ z % 24 = qa i + 2

private def block (i : Axis) (z : ℤ) : ℤ := (z - qa i - 2) / 24

private def Fits (σ : Axis ≃ Axis) (x : Point) : Prop :=
  ∀ i, qb i (x (σ i))

private def qd {σ : Axis ≃ Axis} {x : Point} (h : Fits σ x) : q0 :=
  fun i => ⟨(x (σ i) % 24 - qa i).toNat, by
    have hi := h i
    unfold qb at hi
    omega⟩

private lemma qe {σ : Axis ≃ Axis} {x : Point} (h : Fits σ x) (i : Axis) :
    ((qd h i).val : ℤ) = x (σ i) % 24 - qa i := by
  change (↑(x (σ i) % 24 - qa i).toNat : ℤ) = _
  have hi := (h i).1
  omega

private lemma qf {i : Axis} {z : ℤ} (h : qb i z) :
    0 ≤ z % 24 ∧ z % 24 ≤ 21 := by
  have hi := i.isLt
  unfold qb qa at h
  omega

private lemma qg {z w : ℤ} (hz : 0 ≤ z % 24 ∧ z % 24 ≤ 21)
    (hw : 0 ≤ w % 24 ∧ w % 24 ≤ 21) (hd : (z - w).natAbs ≤ 2) :
    z % 24 - w % 24 = z - w := by
  have hz' := Int.emod_add_mul_ediv z 24
  have hw' := Int.emod_add_mul_ediv w 24
  omega

private lemma qh {i j : Axis} {z w : ℤ} (hz : qb i z) (hw : qb j w)
    (hd : (z - w).natAbs ≤ 2) : i = j := by
  have he := qg (qf hz) (qf hw) hd
  unfold qb qa at hz hw
  apply Fin.ext
  omega

private lemma qi {σ τ : Axis ≃ Axis} {x y : Point}
    (hx : Fits σ x) (hy : Fits τ y) (hd : l1Dist x y ≤ 2) : σ = τ := by
  apply Equiv.ext
  intro i
  obtain ⟨j, hj⟩ := τ.surjective (σ i)
  have hyj := hy j
  rw [hj] at hyj
  have h := qh (hx i) hyj ((q6 x y (σ i)).trans hd)
  simpa [h] using hj.symm

private lemma qj {σ : Axis ≃ Axis} {x y : Point}
    (hx : Fits σ x) (hy : Fits σ y) (hd : l1Dist x y ≤ 2) :
    (∑ i, q3 (qd hx i) (qd hy i)) = l1Dist x y := by
  unfold l1Dist
  apply Fintype.sum_equiv σ
  intro i
  unfold q3
  rw [qe, qe]
  have he := qg (qf (hx i)) (qf (hy i))
    ((q6 x y (σ i)).trans hd)
  congr 1
  omega

private lemma qk {i : Axis} {z w : ℤ} (hd : (z - w).natAbs ≤ 2)
    (hlt : block i z < block i w) :
    (qa i ≤ z % 24 ∧ z % 24 ≤ qa i + 1) ∧
    (qa i + 2 ≤ w % 24 ∧ w % 24 ≤ qa i + 3) := by
  have hzi := Int.emod_add_mul_ediv (z - qa i - 2) 24
  have hwi := Int.emod_add_mul_ediv (w - qa i - 2) 24
  change block i z < block i w at hlt
  let cut := 24 * block i w + qa i + 2
  have hz : cut - 2 ≤ z ∧ z < cut := by
    dsimp [cut, block] at *
    omega
  have hw : cut ≤ w ∧ w ≤ cut + 1 := by
    dsimp [cut, block] at *
    omega
  have hi := i.isLt
  have hs : 0 ≤ qa i ∧ qa i ≤ 18 := by
    unfold qa
    omega
  have hz' : z % 24 = z - cut + qa i + 2 := by
    have h := Int.emod_add_mul_ediv z 24
    dsimp [cut]
    omega
  have hw' : w % 24 = w - cut + qa i + 2 := by
    have h := Int.emod_add_mul_ediv w 24
    dsimp [cut]
    omega
  rw [hz', hw']
  omega

private def Safe (i : Axis) (x : Point) : Prop :=
  ∀ j, ¬ qc i (x j)

private def Uses (x : Point) (i : Axis) : Prop :=
  (∃ σ : Axis ≃ Axis, ∃ h : Fits σ x, q2 (qd h) = i) ∨
  ((¬ ∃ σ : Axis ≃ Axis, Fits σ x) ∧ Safe i x)

private lemma ql {i : Axis} {z : ℤ} (h : qc i z) : qb i z := by
  unfold qc qb at *
  omega

private lemma qm {x : Point} (h : ∀ i, ∃ j, qc i (x j)) :
    ∃ σ : Axis ≃ Axis, Fits σ x := by
  classical
  choose axis haxis using h
  have hi : Function.Injective axis := by
    intro a b hab
    have ha := ql (haxis a)
    rw [hab] at ha
    exact qh ha (ql (haxis b)) (by simp)
  exact ⟨Equiv.ofBijective axis ⟨hi, Finite.injective_iff_surjective.mp hi⟩,
    fun i => ql (haxis i)⟩

private lemma qn (x : Point) : ∃ i, Uses x i := by
  classical
  by_cases h : ∃ σ : Axis ≃ Axis, Fits σ x
  · obtain ⟨σ, hσ⟩ := h
    exact ⟨q2 (qd hσ), Or.inl ⟨σ, hσ, rfl⟩⟩
  · have hs : ∃ i, Safe i x := by
      by_contra! hb
      have hblocked : ∀ i, ∃ j, qc i (x j) := by simpa [Safe] using hb
      exact h (qm hblocked)
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, Or.inr ⟨h, hi⟩⟩

private noncomputable def qo (x : Point) : Axis :=
  (qn x).choose

private lemma qp (x : Point) : Uses x (qo x) :=
  (qn x).choose_spec

private lemma qq {σ : Axis ≃ Axis} {x : Point} {i j : Axis}
    (hx : Fits σ x) (h : qb i (x j)) : σ i = j := by
  obtain ⟨a, ha⟩ := σ.surjective j
  have hb := hx a
  rw [ha] at hb
  have hia := qh h hb (by simp)
  simpa [hia] using ha

private lemma qr {σ : Axis ≃ Axis} {x y : Point} {i j : Axis} (hx : Fits σ x)
    (hxb : qb i (x j)) (hyb : qb i (y j)) (heq : ∀ k, k ≠ j → x k = y k) :
    Fits σ y := by
  have hj := qq hx hxb
  intro k
  by_cases hk : k = i
  · subst k
    simpa [hj] using hyb
  · have hkj : σ k ≠ j := by
      rw [← hj]
      exact fun h => hk (σ.injective h)
    rw [← heq (σ k) hkj]
    exact hx k

private lemma qs {x y : Point} {i j : Axis} (hx : Uses x i) (hy : Uses y i)
    (hd : l1Dist x y ≤ 2) : ¬ block i (x j) < block i (y j) := by
  intro hlt
  have hnear := (q6 x y j).trans hd
  obtain ⟨hl, hr⟩ := qk hnear hlt
  have hxb : qb i (x j) := ⟨hl.1, by have := hl.2; omega⟩
  have hyb : qb i (y j) := ⟨by have := hr.1; omega, hr.2⟩
  have hdiff := qg (qf hxb) (qf hyb) hnear
  have hfar (hs : Safe i x ∨ Safe i y) : 2 ≤ (x j - y j).natAbs := by
    rcases hs with hs | hs
    · have hs' := hs j
      unfold qc at hs'
      omega
    · have hs' := hs j
      unfold qc at hs'
      omega
  have hsame (hs : Safe i x ∨ Safe i y) : ∀ k, k ≠ j → x k = y k :=
    fun _ hk => q7 hk hd (hfar hs)
  rcases hx with ⟨σ, hσ, hcσ⟩ | ⟨hnx, hsx⟩
  · rcases hy with ⟨τ, hτ, hcτ⟩ | ⟨hny, hsy⟩
    · have he := qi hσ hτ hd
      subst τ
      have hj := qq hσ hxb
      have hdx := qe hσ i
      have hdy := qe hτ i
      rw [hj] at hdx hdy
      exact q9 hcσ hcτ (by omega) (by omega)
        (by rwa [qj hσ hτ hd])
    · exact hny ⟨σ, qr hσ hxb hyb (hsame (Or.inr hsy))⟩
  · rcases hy with ⟨τ, hτ, _⟩ | ⟨_, hsy⟩
    · exact hnx ⟨τ, qr hτ hyb hxb (fun k hk => (hsame (Or.inl hsx) k hk).symm)⟩
    · have hs := hsx j
      have hs' := hsy j
      unfold qc at hs hs'
      omega

private lemma qt {x y : Point} {i : Axis} (hx : qo x = i)
    (hy : qo y = i) (hd : l1Dist x y ≤ 2) (j : Axis) :
    block i (x j) = block i (y j) := by
  have hux := hx ▸ qp x
  have huy := hy ▸ qp y
  exact le_antisymm
    (not_lt.mp (qs (j := j) huy hux (by rwa [q8 y x])))
    (not_lt.mp (qs (j := j) hux huy hd))

private def qu (i : Axis) (z : ℤ) : Fin 24 :=
  ⟨((z - qa i - 2) % 24).toNat, by omega⟩

private lemma qv {i : Axis} {x y : ℤ} (hb : block i x = block i y)
    (hr : qu i x = qu i y) : x = y := by
  have hr' := congrArg Fin.val hr
  change ((x - qa i - 2) % 24).toNat = ((y - qa i - 2) % 24).toNat at hr'
  have he : (x - qa i - 2) % 24 = (y - qa i - 2) % 24 := by omega
  have he' := Int.ext_ediv_emod hb he
  omega

private lemma qw (N : ℕ) (p : Fin N → Point) (hinj : Function.Injective p)
    (hstep : ∀ (q : ℕ) (hq : q + 1 < N),
      l1Dist (p ⟨q, by omega⟩) (p ⟨q + 1, hq⟩) ≤ 2)
    (hmono : ∀ q r, qo (p q) = qo (p r)) : N ≤ 24 ^ 4 := by
  cases N with
  | zero => exact Nat.zero_le _
  | succ n =>
    let i := qo (p 0)
    have hc (q : Fin (n + 1)) : qo (p q) = i := hmono q 0
    have hb (q : Fin (n + 1)) (j : Axis) : block i (p q j) = block i (p 0 j) := by
      induction q using Fin.induction with
      | zero => rfl
      | succ r ih =>
        have hr : r.val + 1 < n + 1 := by have := r.isLt; omega
        have hstep' : l1Dist (p r.castSucc) (p r.succ) ≤ 2 := hstep r.val hr
        exact (qt (hc r.castSucc) (hc r.succ) hstep' j).symm.trans ih
    let f (q : Fin (n + 1)) (j : Axis) : Fin 24 := qu i (p q j)
    have hf : Function.Injective f := by
      intro a b hab
      apply hinj
      funext j
      exact qv ((hb a j).trans (hb b j).symm) (congrFun hab j)
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

end Proof_S_mo_52825

theorem OMA.solution : type_of% @OMA.S_mo_52825.main := by
  exact ⟨4, by decide, Proof_S_mo_52825.qo, 24 ^ 4, Proof_S_mo_52825.qw⟩
