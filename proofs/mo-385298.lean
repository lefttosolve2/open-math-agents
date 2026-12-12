import OMAStatements.S_mo_385298
import Mathlib

-- Problem: mo-385298
-- Upstream: https://mathoverflow.net/questions/385298
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_385298
namespace OMA.Aux_mo_385298
variable {F : Type} (K : OrderedField F)

noncomputable abbrev fld : Field F := by
  classical
  letI : Add F := ⟨K.add⟩
  letI : Mul F := ⟨K.mul⟩
  letI : Neg F := ⟨K.neg⟩
  letI : Zero F := ⟨K.zero⟩
  letI : One F := ⟨K.one⟩
  letI : Inv F := ⟨fun x => if x = K.zero then K.zero else K.inv x⟩
  exact Field.ofMinimalAxioms F K.add_assoc K.zero_add
    (fun x => (K.add_comm _ _).trans (K.add_neg x)) K.mul_assoc K.mul_comm K.one_mul
    (fun x h => by
      change K.mul x (if x = K.zero then K.zero else K.inv x) = K.one
      change x ≠ K.zero at h
      rw [if_neg h]
      exact K.mul_inv h)
    (if_pos rfl) K.left_distrib
    ⟨K.zero, K.one, fun h => K.lt_irrefl _ (h ▸ K.zero_lt_one : K.lt K.one K.one)⟩

noncomputable abbrev ord : LinearOrder F := by
  classical
  exact {
    le := fle K
    lt := K.lt
    le_refl := fun _ => Or.inr rfl
    le_trans := by
      rintro a b c (h|rfl) (g|rfl)
      · exact Or.inl (K.lt_trans h g)
      · exact Or.inl h
      · exact Or.inl g
      · exact Or.inr rfl
    le_antisymm := by
      rintro a b (h|h) (g|g)
      · exact (K.lt_irrefl _ (K.lt_trans h g)).elim
      · exact g.symm
      · exact h
      · exact h
    le_total := by
      intro a b
      rcases K.le_total a b with h|h|h
      exact Or.inl (.inl h)
      exact Or.inl (.inr h)
      exact Or.inr (.inl h)
    lt_iff_le_not_ge := by
      intro a b
      constructor
      · intro h
        refine ⟨Or.inl h, ?_⟩
        rintro (g|rfl)
        exact K.lt_irrefl _ (K.lt_trans h g)
        exact K.lt_irrefl _ h
      · rintro ⟨h|rfl,g⟩
        exact h
        exact (g (.inr rfl)).elim
    toDecidableLE := fun _ _ => Classical.propDecidable _
  }

theorem strict : let := fld K; let := ord K; IsStrictOrderedRing F := by
  let := fld K
  let := ord K
  have ha : ∀ {a b : F} (c : F), a < b → c + a < c + b := K.lt_add_left
  exact {
    add_le_add_left := by
      intro a b h c
      rw [add_comm a, add_comm b]
      exact (lt_or_eq_of_le h).elim (fun l => (ha c l).le) (fun e => by rw [e])
    le_of_add_le_add_left := fun a b c h => le_of_not_gt fun l => h.not_gt (ha a l)
    zero_le_one := (show (0:F) < 1 from K.zero_lt_one).le
    mul_lt_mul_of_pos_left := fun _ h _ _ g => K.lt_mul_pos h g
    mul_lt_mul_of_pos_right := by
      intro c h a b g
      rw [mul_comm a, mul_comm b]
      exact K.lt_mul_pos h g
  }


variable {r n : ℕ}

theorem sums (w : Fin r → F) : let := fld K; fsum K w = ∑ i, w i := by
  let := fld K
  change fsum K w = ∑ i, w i
  induction r with
  | zero => simp [fsum]; rfl
  | succ r ih =>
    rw [fsum, Fin.sum_univ_castSucc, ih]
    rfl

theorem divs (a b : F) (h : b ≠ K.zero) : let := fld K; fdiv K a b = a / b := by
  let := fld K
  classical
  change K.mul a (K.inv b) = K.mul a (if b = K.zero then K.zero else K.inv b)
  rw [if_neg h]

theorem scale (A : Fin r → Fin n → F) (w : Fin r → F) (l : F)
    (hl : l ≠ K.zero) (hw : fsum K w ≠ K.zero) :
    algMoment K A (fun i => K.mul l (w i)) = algMoment K A w := by
  let := fld K
  rw [sums] at hw
  change l ≠ 0 at hl
  change ∑ i, w i ≠ 0 at hw
  funext j
  simp only [algMoment, sums]
  change fdiv K (∑ i, l * w i * A i j) (∑ i, l * w i) =
    fdiv K (∑ i, w i * A i j) (∑ i, w i)
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [divs K _ _ (mul_ne_zero hl hw), divs K _ _ hw, mul_div_mul_left _ _ hl]

theorem project (A : Fin r → Fin n → F) (w : Fin r → F) (c : Fin n → F)
    (hw : fsum K w ≠ K.zero) :
    let := fld K
    fdot K c (algMoment K A w) = (∑ i, w i * fdot K c (A i)) / ∑ i, w i := by
  let := fld K
  simp only [fdot, algMoment, divs K _ _ hw]
  simp only [sums]
  change (∑ j, c j * ((∑ i, w i * A i j) / ∑ i, w i)) =
    (∑ i, w i * ∑ j, c j * A i j) / ∑ i, w i
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem plus (a b c : Fin n → F) :
    fdot K (fun j => K.add (a j) (b j)) c = K.add (fdot K a c) (fdot K b c) := by
  let := fld K
  simp only [fdot, sums]
  change (∑ j, (a j + b j) * c j) = (∑ j, a j * c j) + ∑ j, b j * c j
  simp [add_mul, Finset.sum_add_distrib]


section
variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem compareAvg (w v d : Fin r → F) (e : F → F) (he : StrictMono e)
    (hw : ∀ i, 0 < w i) (hs : 0 < ∑ i, w i) (hv : 0 < ∑ i, v i)
    (rel : ∀ i, v i = e (d i) * w i) :
    let m := (∑ i, w i * d i) / ∑ i, w i
    let b := (∑ i, v i * d i) / ∑ i, v i
    m ≤ b ∧ (b = m → ∀ i k, d i = d k) := by
  intro m b
  let g := fun i => (e (d i) - e m) * (d i - m) * w i
  have pos (i) (h : d i ≠ m) : 0 < g i := by
    apply mul_pos _ (hw i)
    rcases lt_or_gt_of_ne h with l|l
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (he l)) (sub_neg.mpr l)
    · exact mul_pos (sub_pos.mpr (he l)) (sub_pos.mpr l)
  have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ g i := by
    by_cases h : d i = m
    · simp [g, h]
    exact (pos i h).le
  have iden : ∑ i, g i = (∑ i, v i * d i) - (∑ i, v i) * m := by
    have eq : ∀ i, g i = v i * d i - v i * m - e m * (w i * d i - w i * m) := by
      intro i
      rw [rel]
      unfold g
      ring
    simp only [eq, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [show (∑ i, w i) * m = ∑ i, w i * d i from mul_div_cancel₀ _ hs.ne',
      sub_self, mul_zero, sub_zero]
  constructor
  · apply (le_div_iff₀ hv).2
    rw [mul_comm, ← sub_nonneg, ← iden]
    exact Finset.sum_nonneg nn
  · intro h
    have z : ∑ i, g i = 0 := by
      rw [iden, mul_comm, (div_eq_iff hv.ne').mp h, sub_self]
    have eq (i) : d i = m := by
      by_contra hn
      exact (pos i hn).ne' ((Finset.sum_eq_zero_iff_of_nonneg nn).mp z i (Finset.mem_univ _))
    exact fun i k => (eq i).trans (eq k).symm

theorem slab (w d : Fin r → F) (m M : F) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) (lo : ∀ i, m ≤ d i) (hi : ∀ i, d i ≤ M) :
    let b := (∑ i, w i * d i) / ∑ i, w i
    m ≤ b ∧ b ≤ M ∧ (b = M ↔ ∀ i, d i < M → w i = 0) := by
  intro b
  have up (i) (_ : i ∈ Finset.univ) := mul_le_mul_of_nonneg_left (hi i) (hw i)
  unfold b
  rw [le_div_iff₀ hs, div_le_iff₀ hs, div_eq_iff hs.ne', mul_comm m, mul_comm M,
    Finset.sum_mul, Finset.sum_mul]
  refine ⟨Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (lo i) (hw i)),
    Finset.sum_le_sum up, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le up]
  constructor
  · intro h i l
    exact (mul_eq_mul_left_iff.mp (h i (Finset.mem_univ _))).resolve_left l.ne
  · intro h i _
    rcases (hi i).eq_or_lt with e|l
    · rw [e]
    · rw [h i l, zero_mul, zero_mul]
end


theorem birch (E : ExpData K) (A : Fin r → Fin n → F) (a b : Fin n → F) (hr : 0 < r) :
    let c := fun j => fsub K (b j) (a j)
    let w := torusWeights K E A a
    let v := torusWeights K E A b
    fle K K.zero (fdot K c (fun j => fsub K (algMoment K A v j) (algMoment K A w j))) ∧
    (algMoment K A v = algMoment K A w ↔ ∀ i k, fdot K c (A i) = fdot K c (A k)) := by
  let := fld K
  let := ord K
  have := strict K
  intro c w v
  let d := fun i => fdot K c (A i)
  let t : Fin r := ⟨0, hr⟩
  have hw (i) : 0 < w i := E.exp_pos _
  have hv (i) : 0 < v i := E.exp_pos _
  have sw : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) ⟨t, Finset.mem_univ _⟩
  have sv : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) ⟨t, Finset.mem_univ _⟩
  have rel (i) : v i = E.exp (d i) * w i := by
    change E.exp (fdot K b (A i)) = K.mul (E.exp (fdot K c (A i))) (E.exp (fdot K a (A i)))
    rw [← E.exp_add, ← plus]
    have eq : (fun j => K.add (c j) (a j)) = b := by
      funext j
      change b j - a j + a j = b j
      exact sub_add_cancel _ _
    rw [eq]
  have cmp := compareAvg w v d E.exp (fun _ _ h => E.exp_strictMono h) hw sw sv rel
  have nw : fsum K w ≠ K.zero := by rw [sums]; exact sw.ne'
  have nv : fsum K v ≠ K.zero := by rw [sums]; exact sv.ne'
  have pw := project K A w c nw
  have pv := project K A v c nv
  constructor
  · have sub (x y : Fin n → F) :
        fdot K c (fun j => fsub K (x j) (y j)) = fdot K c x - fdot K c y := by
      simp only [fdot, sums]
      change (∑ j, c j * (x j - y j)) = (∑ j, c j * x j) - ∑ j, c j * y j
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [sub, pv, pw]
    exact sub_nonneg.mpr cmp.1
  constructor
  · intro h
    apply cmp.2
    exact pv.symm.trans ((congrArg (fdot K c) h).trans pw)
  · intro h
    have eq : v = fun i => K.mul (E.exp (d t)) (w i) := by
      funext i
      rw [rel, show d i = d t from h i t]
      rfl
    rw [eq]
    exact scale K A w _ (show (0:F) < E.exp (d t) from E.exp_pos _).ne' nw

theorem point (w : Fin 2 → F) :
    algMoment K (p1Config K) w 0 = fdiv K (w 1) (K.add (w 0) (w 1)) := by
  let := fld K
  change fdiv K (0 + w 0 * 0 + w 1 * 1) (0 + w 0 + w 1) = fdiv K (w 1) (w 0 + w 1)
  simp

theorem powers (E : ExpData K) (p : ℕ) (a x : Fin n → F) :
    fpow K (E.exp (fdot K a x)) p =
      E.exp (fdot K (fun j => fscale K p (a j)) x) := by
  let := fld K
  let := ord K
  induction p with
  | zero =>
    have z : fdot K (fun _ => K.zero) x = K.zero := by
      rw [fdot, sums]
      change (∑ j, (0:F) * x j) = 0
      simp
    simp only [fpow, fscale, z]
    apply mul_right_cancel₀ (show (0:F) < E.exp K.zero from E.exp_pos _).ne'
    exact (K.one_mul _).trans ((congrArg E.exp (K.zero_add _)).symm.trans (E.exp_add _ _))
  | succ p ih =>
    simp only [fpow, fscale, plus, E.exp_add, ih]


theorem chart (t : F) (h : K.lt K.zero t) :
    let := fld K
    algMoment K (p1Config K) (p1Point K t) 0 = t / (1 + t) := by
  let := fld K
  let := ord K
  have := strict K
  rw [point]
  exact divs K t _ (add_pos one_pos (show 0 < t from h)).ne'

theorem squareChart (t : F) :
    sympMoment K (p1Config K) (p1Point K t) 0 =
      algMoment K (p1Config K) (p1Point K (K.mul t t)) 0 := by
  rw [sympMoment, point, point]
  change fdiv K (K.mul t t) (K.add (K.mul K.one K.one) (K.mul t t)) =
    fdiv K (K.mul t t) (K.add K.one (K.mul t t))
  rw [K.one_mul]

end OMA.Aux_mo_385298
open OMA.Aux_mo_385298

theorem OMA.solution : type_of% @OMA.S_mo_385298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F K r n A
    let := fld K
    refine ⟨?_, ?_, ?_, scale K A, ?_⟩
    · intro w s
      unfold sympMoment
      apply congrArg (algMoment K A)
      funext i
      dsimp only
      split
      · exact neg_mul_neg (w i) (w i)
      · rfl
    · intro E p a
      unfold powMoment torusWeights
      exact congrArg (algMoment K A) (funext fun i => powers K E p a (A i))
    · intro E a
      unfold sympMoment torusWeights
      simp only [plus, E.exp_add]
    · intro w l hl hw
      unfold sympMoment
      have eq (i) : K.mul (K.mul l (w i)) (K.mul l (w i)) =
          K.mul (K.mul l l) (K.mul (w i) (w i)) := mul_mul_mul_comm l _ l _
      simp only [eq]
      exact scale K A _ _ (mul_ne_zero hl hl) hw
  · intro F K r n A w c m M hw hs lo hi
    let := fld K
    let := ord K
    have := strict K
    have hp : 0 < fsum K w := hs
    rw [project K A w c hp.ne']
    rw [sums] at hp
    exact slab w (fun i => fdot K c (A i)) m M hw hp lo hi
  · intro F K E r n A a b hr
    exact birch K E A a b hr
  · intro F K
    let := fld K
    let := ord K
    have := strict K
    intro two idx
    have hi : idx = 0 := rfl
    rw [hi]
    refine ⟨?_, squareChart K, ?_, ?_⟩
    · have h : 0 < two := add_pos one_pos one_pos
      rw [squareChart, chart K two h, chart K (K.mul two two) (mul_pos h h)]
      change (1 + 1 : F) / (1 + (1 + 1)) ≠
        ((1 + 1) * (1 + 1)) / (1 + (1 + 1) * (1 + 1))
      norm_num
    · intro y hy hy'
      have h : 0 < 1 - y := sub_pos.mpr hy'
      change algMoment K (p1Config K) (p1Point K (fdiv K y (1 - y))) 0 = y
      rw [divs K _ _ h.ne', chart K _ (div_pos hy h)]
      have hp : 0 < y := hy
      have hp' : 0 < 1 + y / (1 - y) := add_pos one_pos (div_pos hp h)
      apply (div_eq_iff hp'.ne').mpr
      field_simp
      ring
    · intro t ht
      have h : 0 < t := ht
      rw [chart K t ht]
      intro y
      have p := add_pos one_pos h
      have l : y < 1 := (div_lt_one p).mpr (lt_add_of_pos_left _ one_pos)
      refine ⟨div_pos h p, l, ?_⟩
      change fdiv K y (1 - y) = t
      have q := sub_pos.mpr l
      rw [divs K _ _ q.ne']
      apply (div_eq_iff q.ne').mpr
      unfold y
      field_simp
      ring


