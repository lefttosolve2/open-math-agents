import OMAStatements.S_mo_365463

namespace OMA_mo_365463

open OMA.S_mo_365463

private def gen {n : ℕ} (i : Generator n) : BraidGroup n := PresentedGroup.of i

private theorem qE {n : ℕ} (i j : Generator n) (h : i.val + 2 ≤ j.val) :
    Commute (gen i) (gen j) := by
  show gen i * gen j = gen j * gen i
  simpa only [gen, PresentedGroup.of, ← map_mul] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinRelators n)
      (x := FreeGroup.of i * FreeGroup.of j) (y := FreeGroup.of j * FreeGroup.of i)
      ⟨i, j, Or.inl ⟨h, rfl⟩⟩)

private theorem qD {n : ℕ} (i j : Generator n) (h : i.val + 1 = j.val) :
    gen i * gen j * gen i = gen j * gen i * gen j := by
  simpa only [gen, PresentedGroup.of, ← map_mul] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinRelators n)
      (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i)
      (y := FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)
      ⟨i, j, Or.inr ⟨h, rfl⟩⟩)

private def qq {n : ℕ} {G : Type*} [Group G] (a : Generator n → G)
    (hc : ∀ i j, i.val + 2 ≤ j.val → a i * a j = a j * a i)
    (hb : ∀ i j, i.val + 1 = j.val → a i * a j * a i = a j * a i * a j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (f := a) (by
    rintro w ⟨i, j, (⟨h, rfl⟩ | ⟨h, rfl⟩)⟩
    · simp [hc i j h]
    · simp [hb i j h])

@[simp] private theorem qF {n : ℕ} {G : Type*} [Group G]
    (a : Generator n → G) (hc) (hb) (i : Generator n) :
    qq a hc hb (gen i) = a i := PresentedGroup.toGroup.of _

private def q2 (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  qq (fun _ => Multiplicative.ofAdd (1 : ℤ)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

@[simp] private theorem qg {n : ℕ} (i : Generator n) :
    (q2 n (gen i)).toAdd = 1 := by simp [q2]

private def q8 (n i : ℕ) : BraidGroup n :=
  if h : i < n - 1 then gen ⟨i, h⟩ else 1

@[simp] private theorem q6 {n i : ℕ} (h : i < n - 1) :
    q8 n i = gen ⟨i, h⟩ := dif_pos h

private theorem qA (n : ℕ) {i j : ℕ} (h : i + 2 ≤ j) (hj : j < n - 1) :
    Commute (q8 n i) (q8 n j) := by
  rw [q6 (by omega : i < n - 1), q6 hj]
  exact qE _ _ h

private theorem ql (n : ℕ) {i : ℕ} (h : i + 1 < n - 1) :
    q8 n i * q8 n (i + 1) * q8 n i =
      q8 n (i + 1) * q8 n i * q8 n (i + 1) := by
  rw [q6 (by omega : i < n - 1), q6 h]
  exact qD _ _ rfl

section FullTwist

variable {G : Type*} [Group G]

private def word (s : ℕ → G) (a : ℕ) : ℕ → G
  | 0 => 1
  | k + 1 => word s a k * s (a + k)

private theorem qC (s : ℕ → G) (a k : ℕ) :
    word s a (k + 1) = s a * word s (a + 1) k := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word, ih, word, mul_assoc, show a + (k + 1) = a + 1 + k by omega]

private theorem qw (s : ℕ → G) (x : G) (a k : ℕ)
    (h : ∀ i < k, Commute x (s (a + i))) : Commute x (word s a k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih => exact (ih (fun i hi => h i (by omega))).mul_right (h k (by omega))

private theorem qB (s : ℕ → G) (k : ℕ)
    (hc : ∀ i j, i + 2 ≤ j → j < k → Commute (s i) (s j))
    (hb : ∀ i, i + 1 < k → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
    (i : ℕ) (hi : i + 1 < k) : word s 0 k * s i = s (i + 1) * word s 0 k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases h : i + 1 < k
    · have hp := ih (fun a b hab hl => hc a b hab (by omega))
        (fun a ha => hb a (by omega)) i h
      simp only [word, Nat.zero_add, mul_assoc]
      rw [← (hc i k (by omega) (by omega)).eq, ← mul_assoc, hp, mul_assoc]
    · have hk : k = i + 1 := by omega
      subst k
      have hp : Commute (s (i + 1)) (word s 0 i) :=
        qw s _ _ _ (fun j hj => (hc (0 + j) (i + 1) (by omega) (by omega)).symm)
      simp only [word, Nat.zero_add]
      calc
        (word s 0 i * s i * s (i + 1)) * s i =
            word s 0 i * (s i * s (i + 1) * s i) := by simp only [mul_assoc]
        _ = word s 0 i * (s (i + 1) * s i * s (i + 1)) := by rw [hb i hi]
        _ = s (i + 1) * (word s 0 i * s i * s (i + 1)) := by
          simp only [← hp.eq, ← mul_assoc]

private theorem qm (s : ℕ → G) (k : ℕ)
    (hc : ∀ i j, i + 2 ≤ j → j < k + 1 → Commute (s i) (s j))
    (hb : ∀ i, i + 1 < k + 1 → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
    (i : ℕ) (hi : i < k + 1) :
    Commute (word s 0 (k + 1) ^ (k + 2)) (s i) := by
  let d := word s 0 (k + 1)
  have hs (j : ℕ) (hj : j < k) : d * s j = s (j + 1) * d :=
    qB s (k + 1) hc hb j (by omega)
  have hblock (j : ℕ) (hj : j ≤ k) : d * word s 0 j = word s 1 j * d := by
    induction j with
    | zero => simp [word]
    | succ j ih =>
      simp only [word, Nat.zero_add, Nat.add_comm 1 j]
      rw [← mul_assoc, ih (by omega), mul_assoc, hs j (by omega), ← mul_assoc]
  have hlast : d ^ 2 * s k = s 0 * d ^ 2 := by
    have hl : d = s 0 * word s 1 k := qC s 0 k
    have hr : d = word s 0 k * s k := by simp [d, word]
    rw [pow_two]
    calc
      d * d * s k = s 0 * (word s 1 k * d) * s k := by rw [← mul_assoc, ← hl]
      _ = s 0 * (d * word s 0 k) * s k := by rw [hblock k le_rfl]
      _ = s 0 * (d * d) := by simp only [mul_assoc, ← hr]
  have hshift (j : ℕ) (hj : j ≤ k) : d ^ j * s 0 = s j * d ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, ih (by omega), ← mul_assoc, hs j (by omega), mul_assoc]
  have hzero : Commute (d ^ (k + 2)) (s 0) := by
    show d ^ (k + 2) * s 0 = s 0 * d ^ (k + 2)
    rw [Nat.add_comm k 2, pow_add, mul_assoc, hshift k le_rfl, ← mul_assoc, hlast, mul_assoc]
  change Commute (d ^ (k + 2)) (s i)
  apply (mul_right_cancel (b := d ^ i))
  have hd : Commute (d ^ (k + 2)) (d ^ i) := (Commute.refl d).pow_pow _ _
  calc
    d ^ (k + 2) * s i * d ^ i = d ^ (k + 2) * (d ^ i * s 0) := by
      rw [mul_assoc, hshift i (by omega)]
    _ = d ^ i * (d ^ (k + 2) * s 0) := by rw [← mul_assoc, hd.eq, mul_assoc]
    _ = s i * d ^ (k + 2) * d ^ i := by
      rw [hzero.eq, ← mul_assoc, hshift i (by omega), mul_assoc, ← hd.eq, ← mul_assoc]

end FullTwist

section CrossingCounts

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

private abbrev q3 (α : Type*) [Fintype α] :=
  ↥((Finset.univ : Finset α).offDiag)

private def q5 (a b : α) (h : a ≠ b) : q3 α :=
  ⟨(a, b), by simp [Finset.mem_offDiag, h]⟩

private def q4 (p : Perm α) : Perm (q3 α) where
  toFun x := q5 (p x.val.1) (p x.val.2)
    (p.injective.ne (Finset.mem_offDiag.mp x.property).2.2)
  invFun x := q5 (p.symm x.val.1) (p.symm x.val.2)
    (p.symm.injective.ne (Finset.mem_offDiag.mp x.property).2.2)
  left_inv x := Subtype.ext (by simp [q5])
  right_inv x := Subtype.ext (by simp [q5])

omit [DecidableEq α] in
@[simp] private theorem qj (p : Perm α) (a b : α) (h : a ≠ b) :
    q4 p (q5 a b h) = q5 (p a) (p b) (p.injective.ne h) := rfl

private abbrev qy (α : Type*) [Fintype α] := Multiplicative (q3 α → ℤ)

private def qh : Perm α →* MulAut (qy α) where
  toFun p :=
    { toFun := fun v => Multiplicative.ofAdd (fun x => v.toAdd ((q4 p).symm x))
      invFun := fun v => Multiplicative.ofAdd (fun x => v.toAdd (q4 p x))
      left_inv := fun v => Multiplicative.toAdd.injective (funext fun x => by simp)
      right_inv := fun v => Multiplicative.toAdd.injective (funext fun x => by simp)
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro v
    exact Multiplicative.toAdd.injective (funext fun x =>
      congrArg v.toAdd (Subtype.ext (by rfl)))
  map_mul' p q := by
    apply MulEquiv.ext
    intro v
    exact Multiplicative.toAdd.injective (funext fun x =>
      congrArg v.toAdd (Subtype.ext (by rfl)))

private abbrev qb (α : Type*) [DecidableEq α] [Fintype α] :=
  qy α ⋊[qh] Perm α

private def basis (x : q3 α) : qy α :=
  Multiplicative.ofAdd (fun y => if y = x then 1 else 0)

@[simp] private theorem qa (p : Perm α) (x : q3 α) :
    qh p (basis x) = basis (q4 p x) := by
  apply Multiplicative.toAdd.injective
  funext y
  change (if (q4 p).symm y = x then (1 : ℤ) else 0) =
    if y = q4 p x then 1 else 0
  simp only [Equiv.symm_apply_eq]

private def q0 (a b : α) (h : a ≠ b) : qb α :=
  ⟨basis (q5 a b h), Equiv.swap a b⟩

private theorem qs {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    q0 a b hab * q0 c d hcd = q0 c d hcd * q0 a b hab := by
  have ha := swap_apply_of_ne_of_ne hac had
  have hb := swap_apply_of_ne_of_ne hbc hbd
  have hc := swap_apply_of_ne_of_ne hac.symm hbc.symm
  have hd := swap_apply_of_ne_of_ne had.symm hbd.symm
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, q0, qa, qj,
      ha, hb, hc, hd]
    exact mul_comm _ _
  · change Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b
    rw [mul_swap_eq_swap_mul (Equiv.swap a b), hc, hd]

private theorem qo {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    q0 a b hab * q0 b c hbc * q0 a b hab =
      q0 b c hbc * q0 a b hab * q0 b c hbc := by
  have ha := swap_apply_of_ne_of_ne hab hac
  have hc := swap_apply_of_ne_of_ne hac.symm hbc.symm
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, q0,
      qa, qj, mul_apply, swap_apply_left, swap_apply_right, ha, hc]
    ac_rfl
  · change Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c
    calc
      _ = Equiv.swap a c := by rw [mul_swap_eq_swap_mul (Equiv.swap a b), swap_apply_right,
        hc, mul_swap_mul_self]
      _ = _ := by rw [mul_swap_eq_swap_mul (Equiv.swap b c), ha, swap_apply_left,
        mul_swap_mul_self]

private theorem qf {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d)
    (hbc : b = c) (had : a ≠ d) :
    q0 a b hab * q0 c d hcd * q0 a b hab =
      q0 c d hcd * q0 a b hab * q0 c d hcd := by
  subst c
  exact qo hab had hcd

private def qn (α : Type*) [Fintype α] [DecidableEq α] :
    qb α →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (∑ p, x.left.toAdd p)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change (∑ _ : q3 α, (0 : ℤ)) = 0
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (∑ p, (x.left.toAdd p + y.left.toAdd ((q4 x.right).symm p))) =
      (∑ p, x.left.toAdd p) + ∑ p, y.left.toAdd p
    rw [Finset.sum_add_distrib, (q4 x.right).symm.sum_comp]

@[simp] private theorem qz (a b : α) (hab : a ≠ b) :
    qn α (q0 a b hab) = Multiplicative.ofAdd (1 : ℤ) := by
  apply Multiplicative.toAdd.injective
  change (∑ p : q3 α, if p = q5 a b hab then (1 : ℤ) else 0) = 1
  simp

end CrossingCounts

section Target

open Equiv Equiv.Perm

private def q9 {n : ℕ} (i : Generator n) : Fin n :=
  ⟨i.val, by have := i.isLt; omega⟩

private def q7 {n : ℕ} (i : Generator n) : Fin n :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

private theorem qc {n : ℕ} (i : Generator n) : q9 i ≠ q7 i := by
  intro h
  have hh := congrArg Fin.val h
  change i.val = i.val + 1 at hh
  omega

private def q1 (n : ℕ) : BraidGroup n →* qb (Fin n) :=
  qq (fun i => q0 (q9 i) (q7 i) (qc i))
    (by
      intro i j h
      apply qs
      all_goals
        intro he
        have hh := congrArg Fin.val he
        simp only [q9, q7] at hh
        omega)
    (by
      intro i j h
      apply qf (qc i) (qc j) (Fin.ext h)
      intro he
      have hval := congrArg Fin.val he
      change i.val = j.val + 1 at hval
      omega)

@[simp] private theorem qx {n : ℕ} (i : Generator n) :
    q1 n (gen i) = q0 (q9 i) (q7 i) (qc i) := by
  simp [q1]

private theorem qk (n : ℕ) :
    (qn (Fin n)).comp (q1 n) = q2 n := by
  apply PresentedGroup.ext
  intro i
  change qn _ (q1 n (gen i)) = q2 n (gen i)
  simp [q2]

private def qr (n : ℕ) : BraidGroup n →* Perm (Fin n) :=
  SemidirectProduct.rightHom.comp (q1 n)

private theorem qd {n : ℕ} (hn : 0 < n) :
    Function.Surjective (qr n) := by
  cases n with
  | zero => omega
  | succ k =>
    apply MonoidHom.mrange_eq_top.mp
    apply top_unique
    rw [← mclosure_swap_castSucc_succ k, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    let j : Generator (k + 1) := ⟨i.val, i.isLt⟩
    refine ⟨gen j, ?_⟩
    simp only [qr, MonoidHom.comp_apply, qx, SemidirectProduct.rightHom_eq_right]
    change Equiv.swap (q9 j) (q7 j) = Equiv.swap i.castSucc i.succ
    rfl

private theorem qi {n : ℕ} (hn : 3 ≤ n) (p : Perm (Fin n))
    (h : ∀ q : Perm (Fin n), p * q = q * p) : p = 1 := by
  apply Equiv.ext
  intro a
  change p a = a
  by_contra ha
  obtain ⟨c, hca, hcp⟩ := Fin.exists_ne_and_ne_of_two_lt a (p a) (by omega)
  have he := congrArg (fun q : Perm (Fin n) => q a) (h (Equiv.swap a c))
  simp only [mul_apply, swap_apply_left, swap_apply_of_ne_of_ne ha hcp.symm] at he
  exact hca (p.injective he)

private theorem qe {α : Type*} [DecidableEq α] [Fintype α]
    (x y : q3 α) : ∃ p : Perm α, q4 p x = y := by
  rcases x with ⟨⟨a, b⟩, hx⟩
  rcases y with ⟨⟨c, d⟩, hy⟩
  have hab : a ≠ b := (Finset.mem_offDiag.mp hx).2.2
  have hcd : c ≠ d := (Finset.mem_offDiag.mp hy).2.2
  let p := Equiv.swap a c
  have hpa : p a = c := swap_apply_left _ _
  have hpb : c ≠ p b := hpa ▸ p.injective.ne hab
  refine ⟨Equiv.swap (p b) d * p, Subtype.ext ?_⟩
  change (Equiv.swap (p b) d (p a), Equiv.swap (p b) d (p b)) = (c, d)
  rw [hpa, swap_apply_of_ne_of_ne hpb hcd, swap_apply_left]

private theorem qp {n : ℕ} (hn : 3 ≤ n) (z : BraidGroup n)
    (hz : ∀ y : BraidGroup n, Commute z y) :
    (↑(n * (n - 1)) : ℤ) ∣ (q2 n z).toAdd := by
  have hcomm (y : BraidGroup n) :
      q1 n z * q1 n y = q1 n y * q1 n z := by
    simpa only [map_mul] using congrArg (q1 n) (hz y).eq
  have hp : (q1 n z).right = 1 := by
    apply qi hn
    intro q
    obtain ⟨y, hy⟩ := qd (by omega : 0 < n) q
    change (q1 n y).right = q at hy
    simpa only [SemidirectProduct.mul_right, hy] using
      congrArg SemidirectProduct.right (hcomm y)
  have hinv (q : Perm (Fin n)) :
      qh q (q1 n z).left = (q1 n z).left := by
    obtain ⟨y, hy⟩ := qd (by omega : 0 < n) q
    change (q1 n y).right = q at hy
    have he := congrArg SemidirectProduct.left (hcomm y)
    simp only [SemidirectProduct.mul_left, hp, map_one, MulAut.one_apply, hy] at he
    rw [mul_comm (q1 n z).left (q1 n y).left] at he
    exact (mul_left_cancel he).symm
  let i : Generator n := ⟨0, by omega⟩
  let x := q5 (q9 i) (q7 i) (qc i)
  let c : ℤ := (q1 n z).left.toAdd x
  have hcoord (y : q3 (Fin n)) : (q1 n z).left.toAdd y = c := by
    obtain ⟨p, hp⟩ := qe x y
    have he := congrArg (fun v : qy (Fin n) => v.toAdd (q4 p x)) (hinv p)
    change (q1 n z).left.toAdd ((q4 p).symm (q4 p x)) =
      (q1 n z).left.toAdd (q4 p x) at he
    rw [Equiv.symm_apply_apply, hp] at he
    exact he.symm
  have hcard : Fintype.card (q3 (Fin n)) = n * (n - 1) := by
    simp only [q3, Fintype.card_coe, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  refine ⟨c, ?_⟩
  rw [← qk n]
  change (∑ p : q3 (Fin n), (q1 n z).left.toAdd p) = ↑(n * (n - 1)) * c
  simp only [hcoord, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

end Target

private def twist (n : ℕ) : BraidGroup n := word (q8 n) 0 (n - 1) ^ n

private theorem qv {n : ℕ} (hn : 2 ≤ n) (x : BraidGroup n) :
    Commute (twist n) x := by
  have he : n - 2 + 1 = n - 1 := by omega
  have hf : n - 2 + 2 = n := by omega
  have hgen (i : Generator n) : Commute (twist n) (gen i) := by
    have hi : i.val < n - 2 + 1 := by rw [he]; exact i.isLt
    have hh := qm (q8 n) (n - 2)
      (fun a b hab hl => qA n hab (by omega))
      (fun a ha => ql n (by omega)) i.val hi
    rw [he, hf, q6 i.isLt] at hh
    exact hh
  have hx := PresentedGroup.generated_by (artinRelators n)
    (Subgroup.centralizer {twist n})
    (fun i => Subgroup.mem_centralizer_singleton_iff.mpr (hgen i).eq.symm) x
  exact (Subgroup.mem_centralizer_singleton_iff.mp hx).symm

private theorem qu (n : ℕ) :
    (q2 n (twist n)).toAdd = (↑(n * (n - 1)) : ℤ) := by
  have hword (k : ℕ) (h : k ≤ n - 1) :
      (q2 n (word (q8 n) 0 k)).toAdd = (k : ℤ) := by
    induction k with
    | zero => simp [word]
    | succ k ih =>
      simp only [word, Nat.zero_add, map_mul, toAdd_mul,
        ih (by omega), q6 (by omega : k < n - 1), qg, Nat.cast_succ]
  rw [twist, map_pow, Int.toAdd_pow, hword _ le_rfl]
  simp [mul_comm]

private def scale (c : ℤ) : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (c * x.toAdd)
  map_one' := Multiplicative.toAdd.injective (mul_zero c)
  map_mul' x y := Multiplicative.toAdd.injective (mul_add c x.toAdd y.toAdd)

private theorem qt {n : ℕ} (f : BraidGroup n →* Multiplicative ℤ) :
    ∃ c : ℤ, ∀ x : BraidGroup n, (f x).toAdd = c * (q2 n x).toAdd := by
  let c := (f (q8 n 0)).toAdd
  have hs (i : ℕ) (hi : i < n - 1) : (f (q8 n i)).toAdd = c := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := congrArg (fun x => (f x).toAdd) (ql n hi)
      simp only [map_mul, toAdd_mul] at he
      linarith [ih (by omega)]
  have heq : f = (scale c).comp (q2 n) := by
    apply PresentedGroup.ext
    intro i
    change f (gen i) = (scale c) (q2 n (gen i))
    apply Multiplicative.toAdd.injective
    change (f (gen i)).toAdd = c * (q2 n (gen i)).toAdd
    rw [qg, mul_one]
    simpa only [q6 i.isLt] using hs i.val i.isLt
  exact ⟨c, fun x => congrArg (fun g : BraidGroup n →* Multiplicative ℤ => (g x).toAdd) heq⟩

end OMA_mo_365463

open OMA.S_mo_365463 OMA_mo_365463 in
theorem OMA.solution : type_of% @OMA.S_mo_365463.main := by
  intro m n hm hmn
  rintro ⟨f, hf⟩
  have hn : 3 ≤ n := by omega
  obtain ⟨c, hc⟩ := qt ((q2 n).comp f)
  let first : Generator n := ⟨0, by omega⟩
  obtain ⟨y, hy⟩ := hf (gen first)
  have hunit : c * (q2 m y).toAdd = 1 := by
    simpa only [MonoidHom.comp_apply, hy, qg] using (hc y).symm
  have hcentral (z : BraidGroup n) : Commute (f (twist m)) z := by
    obtain ⟨x, rfl⟩ := hf z
    exact (qv hm x).map f
  obtain ⟨k, hk⟩ := qp hn (f (twist m)) hcentral
  have he : c * (↑(m * (m - 1)) : ℤ) = ↑(n * (n - 1)) * k := by
    simpa only [MonoidHom.comp_apply, qu] using (hc (twist m)).symm.trans hk
  have hd : (↑(n * (n - 1)) : ℤ) ∣ (↑(m * (m - 1)) : ℤ) := by
    refine ⟨k * (q2 m y).toAdd, ?_⟩
    calc
      (↑(m * (m - 1)) : ℤ) = (c * (q2 m y).toAdd) * ↑(m * (m - 1)) := by
        rw [hunit, one_mul]
      _ = (c * ↑(m * (m - 1))) * (q2 m y).toAdd := by ring
      _ = _ := by rw [he, mul_assoc]
  have hdiv : n * (n - 1) ∣ m * (m - 1) := Int.natCast_dvd_natCast.mp hd
  have hlt : m * (m - 1) < n * (n - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega : m - 1 < n - 1) (by omega : 0 < m)
      |>.trans_le (Nat.mul_le_mul_right _ hmn.le)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdiv)
