import OMAStatements.S_mo_275874

-- Problem: Nick Gill, MathOverflow 275874. Lean statement: @jarrettbranch.
-- Finite averaging argument and Lean proof: Hermes for @my-other-github-account.
open scoped BigOperators
namespace Growth
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private theorem move {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ g : V ≃ₗ[K] V, g x = y := by
  let e := LinearEquiv.toSpanNonzeroSingleton K V x hx
  let f := LinearEquiv.toSpanNonzeroSingleton K V y hy
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans f)
  refine ⟨g, ?_⟩
  have hh := hg (e 1)
  change (f (e.symm (e 1)) : V) = g (e 1) at hh
  rw [e.symm_apply_apply] at hh
  simpa [e, f] using hh.symm

private theorem single_bound [Fintype V] (x y : V) (hx : x ≠ 0) :
    Nat.card {g : V ≃ₗ[K] V // g x = y} * Nat.card {v : V // v ≠ 0} ≤ Nat.card (V ≃ₗ[K] V) := by
  classical
  let : Finite (V ≃ₗ[K] V) := Finite.of_injective (fun e : V ≃ₗ[K] V => (e : V → V)) (fun _ _ h => LinearEquiv.ext (congrFun h))
  by_cases hy : y = 0
  · subst y
    have : IsEmpty {g : V ≃ₗ[K] V // g x = 0} := ⟨fun g => hx (g.val.map_eq_zero_iff.mp g.property)⟩
    simp only [Nat.card_of_isEmpty, zero_mul, Nat.zero_le]
  let m (v : {v : V // v ≠ 0}) := (move (K := K) hy v.property).choose
  have hm (v : {v : V // v ≠ 0}) : m v y = v := (move (K := K) hy v.property).choose_spec
  let inj (p : {g : V ≃ₗ[K] V // g x = y} × {v : V // v ≠ 0}) := p.1.val.trans (m p.2)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective inj
  rintro ⟨g,v⟩ ⟨h,w⟩ he
  have hvw : v = w := by
    apply Subtype.ext
    have h1 := congrArg (fun e : V ≃ₗ[K] V => e x) he
    simpa [inj,g.property,h.property,hm] using h1
  subst w
  congr 1
  apply Subtype.ext
  ext z
  apply (m v).injective
  exact congrArg (fun e : V ≃ₗ[K] V => e z) he

open Finset
private theorem tuple_bound [Fintype V] [Fintype (V ≃ₗ[K] V)] {I : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq V] (d : I → V) (j : I) (hj : d j ≠ 0) :
    (∑ T : I → (V ≃ₗ[K] V), if ∑ i, T i (d i) = 0 then 1 else 0) *
      (Fintype.card V - 1) ≤ Fintype.card (I → (V ≃ₗ[K] V)) := by
  classical
  let G := V ≃ₗ[K] V
  let R := {i : I // i ≠ j} → G
  let e := Equiv.funSplitAt j G
  let z (r : R) := - ∑ i ∈ univ.erase j, (e.symm (LinearEquiv.refl K V,r) i) (d i)
  have eqv (T : I → G) : (∑ i, T i (d i)) = 0 ↔ T j (d j) = z (e T).2 := by
    rw [← sum_erase_add univ _ (mem_univ j)]
    have h : ∑ i ∈ univ.erase j, T i (d i) = -z (e T).2 := by
      simp only [z, neg_neg]
      apply sum_congr rfl
      intro i hi
      simp [e, Equiv.funSplitAt_symm_apply, (mem_erase.mp hi).1]
    rw [h]; constructor <;> intro he <;> abel_nf at * <;> grind
  have hh := Fintype.sum_equiv e (fun T => if ∑ i, T i (d i) = 0 then 1 else 0 : (I → G) → ℕ)
    (fun p => if p.1 (d j) = z p.2 then 1 else 0) (fun T => by simp [eqv, e])
  rw [hh, Fintype.sum_prod_type_right, Finset.sum_mul, Fintype.card_congr e, Fintype.card_prod, mul_comm (Fintype.card G)]
  calc
    _ ≤ ∑ _ : R, Fintype.card G := by
      apply sum_le_sum
      intro r _
      have h := single_bound (K := K) (d j) (z r) hj
      have hnon : Nat.card {v : V // v ≠ 0} = Fintype.card V - 1 := by simp
      rw [hnon] at h
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        sum_boole, Nat.cast_id, Fintype.card_subtype] using h
    _ = _ := by simp [R]

private theorem dense {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y] [Nonempty U]
    [DecidableEq X] [DecidableEq Y] (f : U → X → Y)
    (hq : 3 ≤ Fintype.card Y) (hl : Fintype.card Y ^ 3 ≤ Fintype.card X)
    (h : ∀ x x' : X, x ≠ x' →
      (∑ u, if f u x = f u x' then 1 else 0) * (Fintype.card Y - 1) ≤ Fintype.card U) :
    ∃ u, Fintype.card Y < 2 * (univ.image (f u)).card := by
  classical
  let q := Fintype.card Y
  let l := Fintype.card X
  let m := Fintype.card U
  let E (u : U) := ∑ x : X, ∑ y : X, if f u x = f u y then 1 else 0
  have htot : (∑ u, E u) * (q-1) ≤ l * (m * (q-1) + l*m) := by
    simp only [E, sum_mul]
    rw [sum_comm]; refine le_trans (b := ∑ _ : X, (m * (q-1) + l*m)) (sum_le_sum fun x _ => ?_) ?_
    swap; · simp [l]
    rw [sum_comm]
    calc
      _ ≤ ∑ y : X, ((if x = y then m * (q-1) else 0) + m) := by
        apply sum_le_sum; intro y _
        by_cases he : x = y
        · subst y; simp [m]
        · simpa only [he, if_false, zero_add, ← sum_mul] using h x y he
      _ = _ := by simp [sum_add_distrib,l]
  have hc (u : U) : l^2 ≤ (univ.image (f u)).card * E u := by
    let s := univ.image (f u)
    let n (v : Y) := (univ.filter fun x => f u x = v).card
    have hsum : l = ∑ v ∈ s, n v := card_eq_sum_card_fiberwise (fun x _ => mem_image_of_mem _ (mem_univ x))
    have henergy : E u = ∑ v ∈ s, n v ^ 2 := by
      calc
        E u = ∑ x : X, n (f u x) := by simp [E,n,eq_comm,Finset.sum_boole]
        _ = ∑ v ∈ s, ∑ x ∈ univ.filter (fun x => f u x = v), n (f u x) :=
          (sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem _ (mem_univ x)) _).symm
        _ = _ := by
          apply sum_congr rfl; intro v _
          rw [sum_congr rfl (g := fun _ => n v) (fun x hx => congrArg n (mem_filter.mp hx).2)]
          simp [n,pow_two]
    rw [hsum,henergy]; exact sq_sum_le_card_mul_sum_sq
  by_contra! hn
  have hsmall (u : U) : 2*l^2 ≤ q * E u := by nlinarith [hc u, Nat.mul_le_mul_right (E u) (hn u)]
  have hh := sum_le_sum (s := (univ : Finset U)) (fun u _ => hsmall u)
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hh
  have hp : 0 < m := Fintype.card_pos
  have hl' : q^3 ≤ l := hl
  have hq' : 3 ≤ q := hq
  have hqm : q-1+1=q := by omega
  have pos : 0 < l := lt_of_lt_of_le (pow_pos (by omega) _) hl'
  have A1 := Nat.mul_le_mul_left q htot
  have A2 := Nat.mul_le_mul_right (q-1) hh
  change m * (2*l^2) * (q-1) ≤ q * (∑ u, E u) * (q-1) at A2
  have bad : m * l * (2*l*(q-1)) ≤ m*l*(q*(q-1)+q*l) := by nlinarith only [A1,A2]
  have bd := (Nat.le_of_mul_le_mul_left bad (by positivity : 0 < m*l))
  have b2 : l*(q-2) ≤ q*(q-1) := by 
    have t : q-2+2=q := by omega
    nlinarith only [bd, congrArg (l * ·) t, congrArg (l * ·) hqm]
  have : l ≤ q*(q-1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) b2
  nlinarith [Nat.mul_le_mul_right (q^2) hq']

private theorem double_cover {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (f : X → Y) (h : Fintype.card Y < 2 * (univ.image f).card) (v : Y) : ∃ x y, f x + f y = v := by
  classical
  let s := univ.image f
  let t := s.image (v - ·)
  have ht : t.card = s.card := card_image_of_injective _ (Equiv.subLeft v).injective
  have h1 := card_union_add_card_inter s t
  have h2 := card_le_univ (s ∪ t)
  change Fintype.card Y < 2*s.card at h
  have h3 : 0 < (s ∩ t).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp h3
  obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz1
  obtain ⟨w,hw,he⟩ := mem_image.mp hz2
  obtain ⟨y,_,rfl⟩ := mem_image.mp hw
  exact ⟨x,y,by exact (eq_sub_iff_add_eq.mp he.symm)⟩

theorem main : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, 0 < b ∧ ∀ (F : Type) [Field F] [Fintype F] (n : ℕ)
    (A : Finset (Fin n → F)), (Fintype.card (Fin n → F) : ℝ) ^ ε ≤ A.card →
    ∃ T : Fin b → ((Fin n → F) ≃ₗ[F] (Fin n → F)), ∀ v : Fin n → F,
      ∃ a : Fin b → (Fin n → F), (∀ i, a i ∈ A) ∧ ∑ i, T i (a i) = v := by
  classical
  intro ε he
  obtain ⟨h,hh⟩ := exists_nat_ge (3 / ε)
  have h3 : 3 ≤ ε * (h : ℝ) := by simpa [mul_comm] using (div_le_iff₀ he).mp hh
  have hhpos : 0 < h := by
    by_contra! h0
    have hz : h = 0 := by omega
    rw [hz] at h3
    norm_num at h3
  refine ⟨h+h, by omega, ?_⟩
  intro F _ _ n A hA
  let V := Fin n → F
  let q := Fintype.card V
  change (q : ℝ)^ε ≤ A.card at hA
  have hq : 0 < q := Fintype.card_pos
  by_cases hsmall : q < 3
  · have hfull : A = univ := by
      apply eq_univ_of_card
      apply le_antisymm (card_le_univ A)
      change q ≤ A.card
      by_cases h1 : q = 1
      · simpa [h1] using hA
      · have h2 : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
        have hh2 := (Real.one_lt_rpow h2 he).trans_le hA
        have : 1 < A.card := by exact_mod_cast hh2
        omega
    subst A; refine ⟨fun _ => LinearEquiv.refl F _, fun v => ?_⟩
    let j : Fin (h+h) := ⟨0,by omega⟩
    exact ⟨fun i => if i = j then v else 0, by simp, by simp⟩
  let G := V ≃ₗ[F] V
  let : Finite G := Finite.of_injective (fun e : G => (e : V → V)) (fun _ _ heq => LinearEquiv.ext (congrFun heq))
  let : Fintype G := Fintype.ofFinite _
  let X := Fin h → ↥A
  let f (T : Fin h → G) (x : X) : V := ∑ i, T i (x i)
  have hl : q^3 ≤ Fintype.card X := by
    simp only [X,Fintype.card_fun,Fintype.card_coe, Fintype.card_fin]
    have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    have hpow := Real.rpow_le_rpow_of_exponent_le hq1 h3
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast] at hpow
    norm_num at hpow
    exact_mod_cast hpow.trans (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hA h)
  obtain ⟨T,hT⟩ := dense f (by omega : 3 ≤ q) hl (by
    intro x y hne
    obtain ⟨j,hj⟩ : ∃ j, (x j : V) ≠ y j := by contrapose! hne; funext i; exact Subtype.ext (hne i)
    have hb := tuple_bound (K := F) (fun i => (x i : V) - y i) j (sub_ne_zero.mpr hj)
    simpa only [f,map_sub, sum_sub_distrib,sub_eq_zero] using hb)
  refine ⟨Fin.addCases T T, fun v => ?_⟩
  obtain ⟨x,y,hxy⟩ := double_cover (f T) hT v
  refine ⟨Fin.addCases (fun i => (x i : V)) (fun i => (y i : V)), ?_, ?_⟩
  · exact Fin.addCases (fun i => by simp [(x i).property]) (fun i => by simp only [Fin.addCases_right]; exact (y i).property)
  · rw [Fin.sum_univ_add]; simpa only [Fin.addCases_left, Fin.addCases_right] using hxy


end Growth

theorem OMA.solution : type_of% @OMA.S_mo_275874.main := Growth.main
