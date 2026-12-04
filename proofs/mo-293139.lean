import OMAStatements.S_mo_293139

namespace OMA.S_mo_293139

open scoped BigOperators
noncomputable section

private theorem decode_box (s R : ℕ) (y : Vec s) :
    (∃ z : Box s R, decode z = y) ↔ ∀ i, |y i| ≤ (R : ℤ) := by
  constructor
  · rintro ⟨z, rfl⟩ i
    have hi := (z i).isLt
    apply abs_le.mpr
    unfold decode
    omega
  · intro hy
    have hcoord (i : Fin s) := abs_le.mp (hy i)
    have hcast (i : Fin s) : (((y i + (R : ℤ)).toNat : ℕ) : ℤ) = y i + (R : ℤ) :=
      Int.toNat_of_nonneg (by have := (hcoord i).1; omega)
    refine ⟨fun i => ⟨(y i + (R : ℤ)).toNat, ?_⟩, ?_⟩
    · have := (hcoord i).2
      have := hcast i
      omega
    · funext i
      change (((y i + (R : ℤ)).toNat : ℕ) : ℤ) - (R : ℤ) = y i
      rw [hcast i]
      omega

private theorem decode_injective {s R : ℕ} : Function.Injective (@decode s R) := by
  intro z w h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  unfold decode at hi
  omega

private theorem box_card (s R : ℕ) : Fintype.card (Box s R) = BoxBound s R := by
  simp [Box, BoxBound]

private theorem nonzero_coordinate {s : ℕ} {x : Vec s} (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

private theorem primitive_ne_zero {s : ℕ} {y : Vec s} (hy : primitive y) : y ≠ 0 := by
  intro h
  subst y
  have := hy 0 (by intro i; simp)
  omega

private theorem cube_injective : Function.Injective (fun a : ℤ => a^3) := by
  intro a b hab
  have hprod : (a - b) * (a^2 + a*b + b^2) = 0 := by
    calc
      _ = a^3 - b^3 := by ring
      _ = 0 := sub_eq_zero.mpr hab
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · have hzero : (a - b)^2 = 0 := by
      nlinarith only [h, sq_nonneg (a+b), sq_nonneg (a-b)]
    have hz : a - b = 0 := by
      by_contra hne
      exact pow_ne_zero 2 hne hzero
    exact sub_eq_zero.mp hz

private theorem same_cut_coordinates {s : ℕ} {x y z : Vec (s + 1)}
    (i : Fin (s + 1)) (hx : x i ≠ 0) (hy : x ∈ cubicLattice y)
    (hz : x ∈ cubicLattice z) (h : ∀ j : Fin s, y (i.succAbove j) = z (i.succAbove j)) :
    y = z := by
  classical
  have hother (j : Fin (s + 1)) (hj : j ≠ i) : y j = z j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact h k
  change (∑ j, x j * (y j)^3) = 0 at hy
  change (∑ j, x j * (z j)^3) = 0 at hz
  have hsum :
      (∑ j ∈ Finset.univ.erase i, x j * (y j)^3) =
      (∑ j ∈ Finset.univ.erase i, x j * (z j)^3) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hother j (Finset.mem_erase.mp hj).1]
  have hsplitY := Finset.sum_erase_add Finset.univ
    (fun j : Fin (s + 1) => x j * (y j)^3) (Finset.mem_univ i)
  have hsplitZ := Finset.sum_erase_add Finset.univ
    (fun j : Fin (s + 1) => x j * (z j)^3) (Finset.mem_univ i)
  have hp : x i * ((y i)^3 - (z i)^3) = 0 := by
    rw [mul_sub]
    linarith only [hsum, hsplitY, hsplitZ, hy, hz]
  have hi : y i = z i :=
    cube_injective (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hx))
  funext j
  by_cases hj : j = i
  · simpa [hj] using hi
  · exact hother j hj

private theorem short_count (s Y T : ℕ) :
    (shortLattices (s + 1) Y T).card ≤ BoxBound (s + 1) T * BoxBound s Y := by
  classical
  let A := {y : Box (s + 1) Y // y ∈ shortLattices (s + 1) Y T}
  have hex (y : A) : hasShortVector T (decode y.val) := by
    have hy := y.property
    unfold shortLattices at hy
    exact (Finset.mem_filter.mp hy).2
  let pick (y : A) : Box (s + 1) T := Classical.choose (hex y)
  have pick_spec (y : A) : decode (pick y) ≠ 0 ∧
      decode (pick y) ∈ cubicLattice (decode y.val) := Classical.choose_spec (hex y)
  let pivot (x : Box (s + 1) T) : Fin (s + 1) :=
    if hx : decode x ≠ 0 then Classical.choose (nonzero_coordinate hx) else 0
  have pivot_spec (x : Box (s + 1) T) (hx : decode x ≠ 0) : decode x (pivot x) ≠ 0 := by
    simpa [pivot, hx] using Classical.choose_spec (nonzero_coordinate hx)
  let encode (y : A) : Box (s + 1) T × Box s Y :=
    (pick y, fun j => y.val ((pivot (pick y)).succAbove j))
  have henc : Function.Injective encode := by
    intro y z he
    have hfirst : pick y = pick z := congrArg Prod.fst he
    have hsecond (j : Fin s) :
        y.val ((pivot (pick y)).succAbove j) = z.val ((pivot (pick y)).succAbove j) := by
      have hj := congrFun (congrArg Prod.snd he) j
      change y.val ((pivot (pick y)).succAbove j) = z.val ((pivot (pick z)).succAbove j) at hj
      rwa [← hfirst] at hj
    apply Subtype.ext
    apply decode_injective
    have hz : decode (pick y) ∈ cubicLattice (decode z.val) := by
      rw [hfirst]
      exact (pick_spec z).2
    exact same_cut_coordinates (pivot (pick y)) (pivot_spec _ (pick_spec y).1)
      (pick_spec y).2 hz
      (fun j => by simp [decode, hsecond j])
  have hcard := Fintype.card_le_of_injective encode henc
  simpa [A, BoxBound, Fintype.card_prod, Fintype.card_coe, box_card] using hcard

private theorem radii_nonempty {d k : ℕ} {y : Vec (d + 2)}
    (hy : primitive y) (hk : k ≤ d + 1) : (admissibleRadii y k).Nonempty := by
  classical
  obtain ⟨p, hp⟩ := nonzero_coordinate (primitive_ne_zero hy)
  let shift (j : Fin k) := p.succAbove (Fin.castLE hk j)
  have hshift (j : Fin k) : shift j ≠ p := Fin.succAbove_ne _ _
  have hinj : Function.Injective shift := by
    intro i j h
    have he := Fin.succAbove_right_injective h
    exact Fin.ext (congrArg (fun t : Fin (d + 1) => t.val) he)
  let v (j : Fin k) (i : Fin (d + 2)) : ℤ :=
    (if i = shift j then (y p)^3 else 0) - (if i = p then (y (shift j))^3 else 0)
  have hker (j : Fin k) : v j ∈ cubicLattice y := by
    change (∑ i, v j i * (y i)^3) = 0
    simp only [v, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] <;> ring
  have hi : LinearIndependent ℝ (fun j i => (v j i : ℝ)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have he := congrFun hg (shift j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    rw [Finset.sum_eq_single j] at he
    · have hcoef : (v j (shift j) : ℝ) ≠ 0 := by
        have hv : v j (shift j) ≠ 0 := by
          simp [v, hshift j, pow_ne_zero 3 hp]
        exact_mod_cast hv
      exact (mul_eq_zero.mp he).resolve_right hcoef
    · intro l _ hl
      have hne : shift j ≠ shift l := fun he' => hl (hinj he').symm
      simp [v, hne, hshift j]
    · simp
  let r : ℝ := 1 + ∑ j, squaredLength (v j)
  have hnonneg : 0 ≤ ∑ j, squaredLength (v j) :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hpos : 1 ≤ r := by
    change 1 ≤ 1 + _
    linarith only [hnonneg]
  have hsq (j : Fin k) : squaredLength (v j) ≤ r^2 := by
    have hle : squaredLength (v j) ≤ ∑ l, squaredLength (v l) :=
      Finset.single_le_sum (f := fun l => squaredLength (v l))
        (fun l _ => Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Finset.mem_univ j)
    change squaredLength (v j) ≤ r^2
    have hr : squaredLength (v j) ≤ r := by
      change squaredLength (v j) ≤ 1 + ∑ l, squaredLength (v l)
      linarith
    exact hr.trans (by nlinarith)
  exact ⟨r, by linarith, v, hi, fun j => ⟨hker j, hsq j⟩⟩

private theorem coordinates_le_radius {s : ℕ} {x : Vec s} {r : ℝ} (hr : 0 ≤ r)
    (hx : squaredLength x ≤ r^2) (i : Fin s) : |(x i : ℝ)| ≤ r := by
  have he : (x i : ℝ)^2 ≤ squaredLength x :=
    Finset.single_le_sum (f := fun j => (x j : ℝ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have ha : |(x i : ℝ)| ^ 2 = (x i : ℝ)^2 := sq_abs _
  have hh := he.trans hx
  by_contra! hh'
  nlinarith only [hh, ha, hh', hr, mul_pos (sub_pos.mpr hh')
    (show 0 < |(x i : ℝ)| + r by linarith)]

private theorem minimum_ge_one {d k : ℕ} {y : Vec (d + 2)}
    (hy : primitive y) (hk₀ : 1 ≤ k) (hk : k ≤ d + 1) :
    1 ≤ successiveMinimum y k := by
  apply le_csInf (radii_nonempty hy hk)
  rintro r ⟨hr, v, hi, hv⟩
  let j : Fin k := ⟨0, by omega⟩
  have hj : v j ≠ 0 := by
    intro hh
    exact hi.ne_zero j (by ext i; simp [hh])
  obtain ⟨i, hi'⟩ := nonzero_coordinate hj
  have hz : (1 : ℤ) ≤ |v j i| := by
    by_cases h : 0 ≤ v j i
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_neg (lt_of_not_ge h)]
      omega
  exact (by exact_mod_cast hz : (1 : ℝ) ≤ |(v j i : ℝ)|).trans
    (coordinates_le_radius hr (hv j).2 i)

private theorem minimum_ge_succ_of_not_short {d k T : ℕ} {y : Vec (d + 2)}
    (hy : primitive y) (hk₀ : 1 ≤ k) (hk : k ≤ d + 1)
    (hnot : ¬ hasShortVector T y) : (T : ℝ) + 1 ≤ successiveMinimum y k := by
  apply le_csInf (radii_nonempty hy hk)
  rintro r ⟨hr, v, hi, hv⟩
  by_contra! hlt
  let j : Fin k := ⟨0, by omega⟩
  have hj : v j ≠ 0 := by
    intro hh
    exact hi.ne_zero j (by ext i; simp [hh])
  have hb (i : Fin (d + 2)) : |v j i| ≤ (T : ℤ) := by
    have hr' := (coordinates_le_radius hr (hv j).2 i).trans_lt hlt
    have hcast : (|(v j i : ℤ)| : ℝ) < ((T : ℤ) + 1 : ℤ) := by
      push_cast
      exact hr'
    have : |v j i| < (T : ℤ) + 1 := by exact_mod_cast hcast
    omega
  obtain ⟨x, hx⟩ := (decode_box _ _ _).2 hb
  exact hnot ⟨x, by simpa only [hx] using hj, by simpa only [hx] using (hv j).1⟩

private theorem primitive_of_mem {s Y : ℕ} {z : Box s Y} (hz : z ∈ primitiveBox s Y) :
    primitive (decode z) := by
  classical
  unfold primitiveBox at hz
  exact (Finset.mem_filter.mp hz).2

private theorem minimum_average (d Y T : ℕ) (hT : 1 ≤ T) :
    (shortLattices (d + 2) Y T).card ≤ BoxBound (d + 2) T * BoxBound (d + 1) Y ∧
    (∀ y ∈ primitiveBox (d + 2) Y,
      successiveMinimum (decode y) 1 ≤ (T : ℝ) →
      y ∈ shortLattices (d + 2) Y T) ∧
    ∀ X : ℝ, 0 ≤ X →
      (∑ y ∈ primitiveBox (d + 2) Y, (1 + X^d / minimumProduct (decode y))) ≤
      (BoxBound (d + 2) Y : ℝ) * (1 + X^d / (T : ℝ)^d) +
        (BoxBound (d + 2) T * BoxBound (d + 1) Y : ℕ) * X^d := by
  classical
  have hcard := short_count (d+1) Y T
  refine ⟨hcard, ?_, ?_⟩
  · intro y hy hm
    unfold shortLattices
    refine Finset.mem_filter.mpr ⟨hy, ?_⟩
    by_contra hn
    have hge := minimum_ge_succ_of_not_short (primitive_of_mem hy)
      (k := 1) (by omega) (by omega) hn
    linarith
  · intro X hX
    let P := primitiveBox (d + 2) Y
    let base : ℝ := 1 + X^d / (T : ℝ)^d
    have hX' : 0 ≤ X^d := pow_nonneg hX _
    have hT' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hb : 0 ≤ base := by unfold base; positivity
    have hterm (y : Box (d+2) Y) (hy : y ∈ P) :
        1 + X^d / minimumProduct (decode y) ≤ base +
          if hasShortVector T (decode y) then X^d else 0 := by
      have hprim := primitive_of_mem hy
      have hone (j : Fin d) : 1 ≤ successiveMinimum (decode y) (j.val+1) :=
        minimum_ge_one hprim (by omega) (by omega)
      have hprod : 1 ≤ minimumProduct (decode y) := by
        unfold minimumProduct
        simpa using Finset.prod_le_prod (s := Finset.univ)
          (fun j _ => zero_le_one : ∀ j : Fin d, j ∈ Finset.univ → (0 : ℝ) ≤ 1)
          (fun j _ => hone j)
      by_cases hs : hasShortVector T (decode y)
      · rw [if_pos hs]
        have hle := div_le_div_of_nonneg_left hX' (by norm_num : (0:ℝ)<1) hprod
        have hn : 0 ≤ X^d / (T : ℝ)^d := by positivity
        unfold base
        simp only [div_one] at hle
        linarith
      · rw [if_neg hs, add_zero]
        have hm (j : Fin d) : (T : ℝ) ≤ successiveMinimum (decode y) (j.val+1) :=
          le_trans (by linarith)
            (minimum_ge_succ_of_not_short hprim (by omega) (by omega) hs)
        have htp : (T : ℝ)^d ≤ minimumProduct (decode y) := by
          unfold minimumProduct
          simpa using Finset.prod_le_prod (s := Finset.univ)
            (fun j _ => hT'.le : ∀ j : Fin d, j ∈ Finset.univ → (0 : ℝ) ≤ T)
            (fun j _ => hm j)
        have hle := div_le_div_of_nonneg_left hX' (pow_pos hT' _) htp
        unfold base
        linarith only [hle]
    have hP : P.card ≤ BoxBound (d+2) Y := by
      have hi := Finset.card_le_univ P
      simpa [BoxBound, box_card] using hi
    have hP' : (P.card : ℝ) ≤ BoxBound (d+2) Y := by exact_mod_cast hP
    have hcard' : ((shortLattices (d+2) Y T).card : ℝ) ≤
        (BoxBound (d+2) T * BoxBound (d+1) Y : ℕ) := by exact_mod_cast hcard
    calc
      _ ≤ ∑ y ∈ P, (base + if hasShortVector T (decode y) then X^d else 0) :=
        Finset.sum_le_sum hterm
      _ = (P.card : ℝ) * base + ((shortLattices (d+2) Y T).card : ℝ) * X^d := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [P, shortLattices, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hP' hb)
        (mul_le_mul_of_nonneg_right hcard' hX')

end
end OMA.S_mo_293139

theorem OMA.solution : type_of% @OMA.S_mo_293139.main := by
  exact ⟨OMA.S_mo_293139.decode_box, OMA.S_mo_293139.minimum_average⟩
