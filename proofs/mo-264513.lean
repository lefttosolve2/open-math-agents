import OMAStatements.S_mo_264513

namespace OMA.X_mo_264513
open OMA.S_mo_264513 Finset
noncomputable section

variable {K : Type*} [Field K]

private theorem pow_isroot {z : K} (hz : z^23=1) (n : ℕ) : (z^n)^23=1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]

private theorem root_nonzero {x : K} (hx : x^23=1) : x ≠ 0 := by
  intro h
  simp [h] at hx

private theorem root_injective {z : K} (hz : IsPrimitiveRoot z 23) :
    Function.Injective (fun j : Fin 23 => z ^ j.val) := by
  intro i j h
  exact Fin.ext (hz.pow_inj i.isLt j.isLt h)

private theorem geom_zero {u : K} (hu : u^23=1) (hu1 : u ≠ 1) :
    (∑ j : Fin 23, u^j.val)=0 := by
  rw [Fin.sum_univ_eq_sum_range]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hu1)
  rw [geom_sum_mul, hu, sub_self]

private theorem dyadic_cover (k : Fin 23) (hk : k ≠ 0) :
    ∃ e : Fin 11, ((2^e.val)%23 = k.val) ∨ ( (k.val + 2^e.val)%23 = 0) := by
  revert k
  decide

private theorem dyadic_injective : Function.Injective (fun i : Fin 11 => (2^i.val)%23) := by
  decide

private def difference (i j : Fin 23) : Fin 23 :=
  ⟨(i.val+23-j.val)%23, Nat.mod_lt _ (by decide)⟩

private theorem diff_self (i : Fin 23) : difference i i = 0 := by
  apply Fin.ext
  change (i.val+23-i.val)%23=0
  have h : i.val+23-i.val=23 := by omega
  rw [h]

private theorem pow_diff {u : K} (hu : u^23=1) (i j : Fin 23) :
    u^(difference i j).val = u^i.val * (u⁻¹)^j.val := by
  have hn : j.val ≤ 23 := j.isLt.le
  rw [difference, ← pow_eq_pow_mod _ hu]
  have H : i.val+23-j.val=i.val+(23-j.val) := by omega
  rw [H, pow_add, pow_sub₀ u (root_nonzero hu) hn, hu, one_mul, inv_pow]

private theorem root_fixed {x : K} (hx : x^23=1) : x^2048=x := by
  rw [show 2048=23*89+1 by decide, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]

variable [CharP K 2]

private theorem two_zero : (2 : K) = 0 := CharP.cast_eq_zero K 2

private theorem add_self_zero (x : K) : x+x=0 := by
  rw [← two_mul, two_zero, zero_mul]

-- An odd zero sum of five roots would realize every nonzero exponent difference.
private theorem no_five_indices {z : K} (hz : IsPrimitiveRoot z 23)
    (b : Fin 5 → Fin 23) : (∑ i, z^(b i).val) ≠ 0 := by
  classical
  intro h
  let coeff (d : Fin 23) : K :=
    ∑ i : Fin 5, ∑ j : Fin 5, if difference (b i) (b j)=d then 1 else 0
  have eval (u : K) (hu : u^23=1) :
      (∑ d : Fin 23, coeff d * u^d.val) =
        (∑ i : Fin 5, u^(b i).val)*(∑ j : Fin 5, (u⁻¹)^(b j).val) := by
    have H : (∑ d : Fin 23, coeff d * u^d.val) =
        ∑ i : Fin 5, ∑ j : Fin 5, u^(difference (b i) (b j)).val := by
      calc
        _ = ∑ d : Fin 23, ∑ i : Fin 5, ∑ j : Fin 5,
            if difference (b i) (b j)=d then u^d.val else 0 := by
          simp only [coeff, Finset.sum_mul, ite_mul, one_mul, zero_mul]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
          simp [eq_comm]
    rw [H, Finset.sum_mul]
    simp only [Finset.mul_sum, pow_diff hu]
  have frob (e : Fin 11) : (∑ i : Fin 5, (z^(2^e.val))^(b i).val)=0 := by
    rw [← zero_pow (show 2^e.val ≠ 0 by positivity), ← h, sum_pow_char_pow 2]
    simp only [← pow_mul]
    simp [Nat.mul_comm]
  have he (k : Fin 23) : (∑ d : Fin 23, (coeff d-1)*(z^d.val)^k.val)=0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, one_mul, ← pow_mul]
    simp_rw [show ∀ d : Fin 23, d.val*k.val=k.val*d.val from fun _ => Nat.mul_comm _ _,
      pow_mul z k.val]
    rw [eval _ (pow_isroot hz.pow_eq_one k.val)]
    by_cases hk : k=0
    · subst k
      simp only [Fin.val_zero, pow_zero, inv_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      change (5:K)*5 - 23 = 0
      rw [show (5:K)*5 - 23 = 2 by norm_num, two_zero]
    · have hk1 := hz.pow_ne_one_of_pos_of_lt (by
        intro h0
        exact hk (Fin.ext h0)) k.isLt
      rw [geom_zero (pow_isroot hz.pow_eq_one _) hk1, sub_zero]
      obtain ⟨e, he|he⟩ := dyadic_cover k hk
      · have H : z^k.val=z^(2^e.val) := by rw [pow_eq_pow_mod (2^e.val) hz.pow_eq_one, he]
        rw [H, frob e, zero_mul]
      · have H : (z^k.val)⁻¹=z^(2^e.val) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add, pow_eq_pow_mod _ hz.pow_eq_one, he, pow_zero]
        rw [H, frob e, mul_zero]
  have hcoeff := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (root_injective hz) he
  let candidates : Finset (Fin 23) :=
    insert 0 ((Finset.univ : Finset (Fin 5)).offDiag.image
      (fun p => difference (b p.1) (b p.2)))
  have hc (i j : Fin 5) : difference (b i) (b j) ∈ candidates := by
    by_cases heq : i=j
    · subst j
      simp [candidates, diff_self]
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨(i,j), by simp [heq], rfl⟩
  have card : candidates.card ≤ 21 := calc
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ ((Finset.univ : Finset (Fin 5)).offDiag).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le _
    _ = 21 := by simp [Finset.offDiag_card]
  have hall : (Finset.univ : Finset (Fin 23)) ⊆ candidates := by
    intro d hd
    by_contra hm
    have hneq (i j : Fin 5) : difference (b i) (b j) ≠ d := by
      intro heq
      exact hm (heq ▸ hc i j)
    have hzero : coeff d = 0 := by simp [coeff, hneq]
    have hi := congrFun hcoeff d
    simp [hzero] at hi
  have hh := Finset.card_le_card hall
  simp at hh
  omega

private theorem no_five_roots {z : K} (hz : IsPrimitiveRoot z 23) (w : Fin 5 → K)
    (hw : ∀ i, (w i)^23=1) : ∑ i, w i ≠ 0 := by
  classical
  have h (i : Fin 5) : ∃ j : Fin 23, z^j.val=w i := by
    obtain ⟨j,hj,he⟩ := hz.eq_pow_of_pow_eq_one (hw i)
    exact ⟨⟨j,hj⟩,he⟩
  choose b hb using h
  simpa only [hb] using no_five_indices hz b

private def firstFactor (t : K) : K := 1+t+t^5+t^6+t^7+t^9+t^11

private def secondFactor (t : K) : K := 1+t^2+t^4+t^5+t^6+t^10+t^11

-- The two reciprocal factors of the sum of the first 23 powers have seven terms each.
private theorem factor_zero {t : K} (ht : t^23=1) (hne : t ≠ 1) :
    firstFactor t = 0 ∨ secondFactor t = 0 := by
  have h :
      firstFactor t * secondFactor t = (∑ i : Fin 23, t^i.val) +
        (2:K)*(t^5+t^6+t^7+t^9+t^10+3*t^11+t^12+t^13+t^15+t^16+t^17) := by
    simp only [firstFactor, secondFactor, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero]
    ring
  rw [geom_zero ht hne, two_zero, zero_mul, add_zero] at h
  exact mul_eq_zero.mp h

private theorem lin_add (a : Fin 11 → K) (x y : K) :
    linearized a (x+y) = linearized a x + linearized a y := by
  simp only [linearized, add_pow_char_pow x y 2, mul_add, Finset.sum_add_distrib]

private theorem lin_sum (a : Fin 11 → K) {ι : Type*} (I : Finset ι) (f : ι → K) :
    linearized a (∑ i ∈ I, f i) = ∑ i ∈ I, linearized a (f i) := by
  let A : K →+ K :=
    { toFun := linearized a
      map_zero' := by simp [linearized, zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))]
      map_add' := lin_add a }
  exact map_sum A f I

private theorem collision_forbidden {z : K} (hz : IsPrimitiveRoot z 23) (a : Fin 11 → K)
    (F : ∀ x : K, x^23=1 → (linearized a x)^23=1)
    {x y : K} (hx : x^23=1) (hy : y^23=1) (hxy : x ≠ y) :
    linearized a x ≠ linearized a y := by
  intro he
  let t := y/x
  have ht : t^23=1 := by
    dsimp [t]
    rw [div_pow, hy, hx, div_one]
  have hxt : x*t=y := by
    dsimp [t]
    field_simp [root_nonzero hx, mul_comm]
  have ht1 : t ≠ 1 := by
    intro h
    exact hxy (by simpa [h] using hxt)
  have kill (w : Fin 5 → K) (hw : ∀ j, w j ^ 23 = 1)
      (hsum : x+y+(∑ j, w j)=0) : False := by
    apply no_five_roots hz (fun j => linearized a (w j)) (fun j => F (w j) (hw j))
    have hh := congrArg (linearized a) hsum
    rw [lin_add, lin_add, he, add_self_zero, zero_add, lin_sum] at hh
    simpa [linearized, zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))] using hh
  rcases factor_zero ht ht1 with h|h
  · let w : Fin 5 → K := ![x*t^5, x*t^6, x*t^7, x*t^9, x*t^11]
    apply kill w
    · intro j
      fin_cases j <;> simp [w, Matrix.cons_val_zero, mul_pow, hx, pow_isroot ht]
    · simp only [w, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero]
      rw [← hxt]
      unfold firstFactor at h
      linear_combination x * h
  · let b := x/(t^4)
    have hb4 : b*t^4=x := by
      dsimp [b]
      exact div_mul_cancel₀ x (pow_ne_zero _ (root_nonzero ht))
    have hb5 : b*t^5=y := by rw [pow_succ, ← mul_assoc, hb4, hxt]
    have hb : b^23=1 := by
      dsimp [b]
      rw [div_pow, hx, pow_isroot ht, div_one]
    let w : Fin 5 → K := ![b, b*t^2, b*t^6, b*t^10, b*t^11]
    apply kill w
    · intro j
      fin_cases j <;> simp [w, Matrix.cons_val_zero, mul_pow, hb, pow_isroot ht]
    · simp only [w, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero]
      rw [← hb4, ← hb5]
      unfold secondFactor at h
      linear_combination b * h

-- The Frobenius difference has zero moments against a Vandermonde matrix.
private theorem coefficient_fixed {z : K} (hz : IsPrimitiveRoot z 23) (a : Fin 11 → K)
    (F : ∀ x : K, x^23=1 → (linearized a x)^23=1) (i : Fin 11) : a i ^ 2048 = a i := by
  have hI : Function.Injective (fun j : Fin 11 => z^(2^j.val)) := by
    intro j k h
    change z^(2^j.val) = z^(2^k.val) at h
    have h' := h
    rw [pow_eq_pow_mod (2^j.val) hz.pow_eq_one, pow_eq_pow_mod (2^k.val) hz.pow_eq_one] at h'
    apply dyadic_injective
    exact hz.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h'
  let b (j : Fin 11) := a j ^ 2048 - a j
  have H (j : Fin 11) : (∑ k : Fin 11, b k * (z^(2^k.val))^j.val)=0 := by
    let u := z^j.val
    have hu := pow_isroot hz.pow_eq_one j.val
    have hfu := root_fixed (F u hu)
    have hsum : (linearized a u)^2048 = ∑ k : Fin 11, a k ^ 2048 * u^(2^k.val) := by
      rw [show 2048=2^11 by decide, linearized, sum_pow_char_pow 2]
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_pow, ← pow_mul, Nat.mul_comm (2^k.val) (2^11), pow_mul u (2^11)]
      have hf : u^(2^11)=u := root_fixed hu
      rw [hf]
    simp only [b, sub_mul, Finset.sum_sub_distrib, ← pow_mul]
    simp_rw [show ∀ k : Fin 11, 2^k.val * j.val = j.val * 2^k.val from fun _ => Nat.mul_comm _ _,
      pow_mul z j.val]
    change (∑ k, a k ^ 2048 * u^(2^k.val)) - linearized a u = 0
    rw [← hsum, hfu, sub_self]
  have hzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hI H
  exact sub_eq_zero.mp (congrFun hzero i)

end
end OMA.X_mo_264513

open OMA.S_mo_264513 OMA.X_mo_264513

theorem OMA.solution : type_of% @OMA.S_mo_264513.main := by
  classical
  intro K _ _ z hz a
  constructor
  · intro h
    have hmap (x : K) (hx : x^23=1) : (linearized a x)^23=1 := by
      obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one hx
      exact h ⟨j,hj⟩
    refine ⟨coefficient_fixed hz a hmap, ?_⟩
    have hindex (j : Fin 23) : ∃ k : Fin 23, linearized a (z^j.val)=z^k.val := by
      obtain ⟨k,hk,he⟩ := hz.eq_pow_of_pow_eq_one (h j)
      exact ⟨⟨k,hk⟩,he.symm⟩
    choose f hf using hindex
    have hinj : Function.Injective f := by
      intro i j he
      by_contra hn
      have hneq : z^i.val ≠ z^j.val := (root_injective hz).ne hn
      exact collision_forbidden hz a hmap (pow_isroot hz.pow_eq_one _)
        (pow_isroot hz.pow_eq_one _) hneq (by rw [hf, hf, he])
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩
  · rintro ⟨_,f,hf⟩ j
    rw [hf]
    exact pow_isroot hz.pow_eq_one _
