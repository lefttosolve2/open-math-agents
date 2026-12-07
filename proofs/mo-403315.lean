import OMAStatements.S_mo_403315

open OMA.S_mo_403315
open scoped BigOperators

section

variable {R : Type} [CommRing R] {g : ℕ}

private lemma pairing_add (x y z : Lattice R g) :
    pairing (x + y) z = pairing x z + pairing y z := by
  simp only [pairing, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma pairing_smul (t : R) (x y : Lattice R g) :
    pairing (t • x) y = t * pairing x y := by
  simp only [pairing, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma pairing_self (x : Lattice R g) : pairing x x = 0 := by
  simp [pairing, mul_comm]

private lemma pairing_sub (x y z : Lattice R g) :
    pairing (x - y) z = pairing x z - pairing y z := by
  have h := pairing_add (x - y) y z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private def transvection (v : Lattice R g) (t : R) : Equiv.Perm (Lattice R g) where
  toFun := twistAction v t
  invFun := twistAction v (-t)
  left_inv x := by
    simp only [twistAction, pairing_sub, pairing_smul, pairing_self, mul_zero, sub_zero, neg_mul]
    module
  right_inv x := by
    simp only [twistAction, pairing_sub, pairing_smul, pairing_self, mul_zero, sub_zero, neg_mul]
    module

private lemma pairing_flip (x y : Lattice R g) : pairing x y = -pairing y x := by
  rw [pairing, pairing, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma pairing_right_sub (x y z : Lattice R g) :
    pairing x (y - z) = pairing x y - pairing x z := by
  rw [pairing_flip x (y-z), pairing_sub, pairing_flip y x, pairing_flip z x]
  ring

private lemma pairing_right_smul (t : R) (x y : Lattice R g) :
    pairing x (t • y) = t * pairing x y := by
  rw [pairing_flip x (t • y), pairing_smul, pairing_flip y x]
  ring

private lemma twist_apply (v : Lattice R g) (t : R) (x : Lattice R g) :
    transvection v t x = x - (t * pairing x v) • v := rfl

private lemma twist_inv_apply (v : Lattice R g) (t : R) (x : Lattice R g) :
    (transvection v t)⁻¹ x = x - ((-t) * pairing x v) • v := rfl

private lemma twist_preserves (v : Lattice R g) (t : R) (x y : Lattice R g) :
    pairing (transvection v t x) (transvection v t y) = pairing x y := by
  simp only [twist_apply, pairing_right_sub, pairing_right_smul, pairing_sub, pairing_smul,
    pairing_self, mul_zero, sub_zero]
  rw [pairing_flip v y]
  ring

private lemma pair_second (x : Lattice R g) (i : Fin g) :
    pairing x (second i.val) = (x i).1 := by
  simp [pairing, second, mul_ite, Fin.val_inj]

private lemma pair_first (x : Lattice R g) (i : Fin g) :
    pairing x (first i.val) = -(x i).2 := by
  simp [pairing, first, mul_ite, Fin.val_inj]

private lemma seconds_pair (i j : ℕ) :
    pairing (second i : Lattice R g) (second j) = 0 := by
  simp [pairing, second]

private lemma second_cycle (i : ℕ) :
    (cycle (2 * (i + 1)) : Lattice R g) = second i := by
  have hm : 2 * (i + 1) % 2 = 0 := by omega
  simp [cycle, hm]

private lemma gap_cycle (i : ℕ) :
    (cycle (2 * (i + 1) + 1) : Lattice R g) = first (i+1) - first i := by
  have hd : (2 * (i + 1) + 1) / 2 = i+1 := by omega
  simp [cycle, hd]

private lemma gap_pairs (i : ℕ) (hi : i + 1 < g) :
    pairing (second i : Lattice R g) (cycle (2*(i+1)+1)) = 1 ∧
    pairing (cycle (2*(i+1)+1) : Lattice R g) (second (i+1)) = 1 := by
  let a : Fin g := ⟨i, by omega⟩
  let b : Fin g := ⟨i+1, hi⟩
  rw [gap_cycle, pairing_right_sub, pairing_sub]
  change pairing (second i : Lattice R g) (first b.val) - pairing (second i) (first a.val) = 1 ∧
    pairing (first (i+1) : Lattice R g) (second b.val) -
      pairing (first i : Lattice R g) (second b.val) = 1
  rw [pair_first _ b, pair_first _ a, pair_second _ b, pair_second _ b]
  simp [a, b, first, second]

private lemma gap_orthogonal (i k : ℕ) (hk : k < g) (h₁ : k ≠ i) (h₂ : k ≠ i+1) :
    pairing (second k : Lattice R g) (cycle (2*(i+1)+1)) = 0 := by
  let d : Fin g := ⟨k, hk⟩
  rw [gap_cycle, pairing_flip (second k), pairing_sub]
  change -(pairing (first (i+1) : Lattice R g) (second d.val) -
      pairing (first i : Lattice R g) (second d.val)) = 0
  rw [pair_second _ d, pair_second _ d]
  simp [first, d, h₁, h₂]

private lemma standard_mem (oddChain : Bool) (k : ℕ) (hk : 0 < k) (hbound : k ≤ 2*g) :
    transvection (cycle k : Lattice R g) 1 ∈ monodromy R g oddChain := by
  apply Subgroup.subset_closure
  refine ⟨k, hk, ?_, fun _ => rfl⟩
  split <;> omega

private lemma second_mem (oddChain : Bool) (i : ℕ) (hi : i < g) :
    transvection (second i : Lattice R g) 1 ∈ monodromy R g oddChain := by
  rw [← second_cycle]
  exact standard_mem oddChain _ (by omega) (by omega)

private def rootAction (u w : Lattice R g) (t : R) (x : Lattice R g) : Lattice R g :=
  x - (t * pairing x w) • u - (t * pairing x u) • w

private lemma root_add (u w : Lattice R g) (huw : pairing u w = 0) (t s : R)
    (x : Lattice R g) :
    rootAction u w (t+s) x = rootAction u w t (rootAction u w s x) := by
  have hwu : pairing w u = 0 := by rw [pairing_flip w u, huw, neg_zero]
  simp only [rootAction, pairing_sub, pairing_smul, pairing_self, huw, hwu,
    mul_zero, sub_zero]
  module

private def rootHom (u w : Lattice R g) (huw : pairing u w = 0) :
    Multiplicative R →* Equiv.Perm (Lattice R g) where
  toFun t :=
    { toFun := rootAction u w t.toAdd
      invFun := rootAction u w (-t.toAdd)
      left_inv := fun x => by rw [← root_add _ _ huw, neg_add_cancel]; simp [rootAction]
      right_inv := fun x => by rw [← root_add _ _ huw, add_neg_cancel]; simp [rootAction] }
  map_one' := by
    apply Equiv.ext
    intro x
    change rootAction u w 0 x = x
    simp [rootAction]
  map_mul' t s := by
    apply Equiv.ext
    intro x
    exact root_add _ _ huw _ _ x

private def coxeter (u v w : Lattice R g) : Equiv.Perm (Lattice R g) :=
  transvection u 1 * transvection v 1 * transvection w 1

private lemma coxeter_apply (u v w : Lattice R g)
    (huv : pairing u v = 1) (hvw : pairing v w = 1) (huw : pairing u w = 0)
    (x : Lattice R g) :
    coxeter u v w x =
      x - (pairing x u + pairing x v + pairing x w) • u -
        (pairing x v + pairing x w) • v - (pairing x w) • w := by
  have hvu : pairing v u = -1 := by rw [pairing_flip v u, huv]
  have hwv : pairing w v = -1 := by rw [pairing_flip w v, hvw]
  have hwu : pairing w u = 0 := by rw [pairing_flip w u, huw, neg_zero]
  simp only [coxeter, Equiv.Perm.mul_apply, twist_apply, one_mul, pairing_sub, pairing_smul,
    hvu, hwv, hwu, mul_zero, sub_zero, mul_neg, mul_one, sub_neg_eq_add]
  module

private lemma coxeter_four (u v w : Lattice R g)
    (huv : pairing u v = 1) (hvw : pairing v w = 1) (huw : pairing u w = 0)
    (x : Lattice R g) :
    ((coxeter u v w)^4) x = transvection (u+w) 2 x := by
  let C := coxeter u v w
  have hvu : pairing v u = -1 := by rw [pairing_flip v u, huv]
  have hwv : pairing w v = -1 := by rw [pairing_flip w v, hvw]
  have hwu : pairing w u = 0 := by rw [pairing_flip w u, huw, neg_zero]
  have Cx (y : Lattice R g) : C y = y - (pairing y u + pairing y v + pairing y w) • u -
      (pairing y v + pairing y w) • v - (pairing y w) • w :=
    coxeter_apply u v w huv hvw huw y
  have cu (y : Lattice R g) : pairing (C y) u = pairing y u + pairing y v + pairing y w := by
    rw [Cx]
    simp only [pairing_sub, pairing_smul, pairing_self, hvu, hwu]
    ring
  have cv (y : Lattice R g) : pairing (C y) v = -pairing y u := by
    rw [Cx]
    simp only [pairing_sub, pairing_smul, pairing_self, huv, hwv]
    ring
  have cw (y : Lattice R g) : pairing (C y) w = -pairing y v := by
    rw [Cx]
    simp only [pairing_sub, pairing_smul, pairing_self, huw, hvw]
    ring
  have C₂ (y : Lattice R g) : C (C y) =
      y - (pairing y u + pairing y v + 2 * pairing y w) • u -
        (pairing y w - pairing y u) • v - (pairing y w - pairing y v) • w := by
    rw [Cx (C y), cu, cv, cw, Cx y]
    module
  have C₂u (y : Lattice R g) : pairing (C (C y)) u = pairing y w := by
    rw [cu, cu, cv, cw]
    ring
  have C₂v (y : Lattice R g) : pairing (C (C y)) v = -(pairing y u+pairing y v+pairing y w) := by
    rw [cv, cu]
  have C₂w (y : Lattice R g) : pairing (C (C y)) w = pairing y u := by
    rw [cw, cv, neg_neg]
  have hsum : pairing x (u+w) = pairing x u + pairing x w := by
    rw [pairing_flip x, pairing_add, pairing_flip u x, pairing_flip w x]
    ring
  change C (C (C (C x))) = _
  rw [C₂ (C (C x)), C₂u, C₂v, C₂w, C₂ x, twist_apply, hsum]
  module

private def exchange (u v w : Lattice R g) : Equiv.Perm (Lattice R g) :=
  transvection v 1 * transvection u 1 * transvection w 1 * transvection v 1

private lemma exchange_left (u v w : Lattice R g)
    (huv : pairing u v = 1) (hvw : pairing v w = 1) (huw : pairing u w = 0) :
    exchange u v w u = w := by
  have hvu : pairing v u = -1 := by rw [pairing_flip v u, huv]
  have hwv : pairing w v = -1 := by rw [pairing_flip w v, hvw]
  have hwu : pairing w u = 0 := by rw [pairing_flip w u, huw, neg_zero]
  simp only [exchange, Equiv.Perm.mul_apply, twist_apply, one_mul, pairing_sub, pairing_smul,
    pairing_self, huv, hvu, hvw, hwv, huw, hwu]
  module

private lemma exchange_right (u v w : Lattice R g)
    (huv : pairing u v = 1) (hvw : pairing v w = 1) (huw : pairing u w = 0) :
    exchange u v w w = u := by
  have hvu : pairing v u = -1 := by rw [pairing_flip v u, huv]
  have hwv : pairing w v = -1 := by rw [pairing_flip w v, hvw]
  have hwu : pairing w u = 0 := by rw [pairing_flip w u, huw, neg_zero]
  simp only [exchange, Equiv.Perm.mul_apply, twist_apply, one_mul, pairing_sub, pairing_smul,
    pairing_self, huv, hvu, hvw, hwv, hwu]
  module

private lemma pairing_right_add (x y z : Lattice R g) :
    pairing x (y + z) = pairing x y + pairing x z := by
  rw [pairing_flip x (y+z), pairing_add, pairing_flip y x, pairing_flip z x]
  ring

private lemma twist_sub (v : Lattice R g) (t : R) (x y : Lattice R g) :
    transvection v t (x-y) = transvection v t x - transvection v t y := by
  simp only [twist_apply, pairing_sub]
  module

private lemma twist_smul (v : Lattice R g) (t s : R) (x : Lattice R g) :
    transvection v t (s • x) = s • transvection v t x := by
  simp only [twist_apply, pairing_smul]
  module

private lemma adjacent_root (u v w : Lattice R g)
    (huv : pairing u v = 1) (hvw : pairing v w = 1) (huw : pairing u w = 0)
    (x : Lattice R g) :
    ((coxeter u v w)^4 * ((transvection u 1)⁻¹)^2 * ((transvection w 1)⁻¹)^2) x =
      rootAction u w 2 x := by
  have hwu : pairing w u = 0 := by rw [pairing_flip w u, huw, neg_zero]
  simp only [pow_two, Equiv.Perm.mul_apply, coxeter_four u v w huv hvw huw, twist_apply,
    twist_inv_apply, rootAction, pairing_right_add, pairing_sub, pairing_smul, pairing_self,
    huw, hwu, mul_zero, sub_zero, neg_mul, one_mul]
  module

private lemma root_word (oddChain : Bool) (i j : ℕ) (hij : i < j) (hj : j < g) :
    ∃ e ∈ monodromy R g oddChain, ∀ x : Lattice R g, e x =
      rootAction (second i) (second j) 2 x := by
  let G := monodromy R g oddChain
  have run (d : ℕ) (hd : i + 1 + d < g) :
      ∃ e ∈ G, ∀ x : Lattice R g, e x = rootAction (second i) (second (i+1+d)) 2 x := by
    induction d with
    | zero =>
      simp only [add_zero] at hd ⊢
      let u : Lattice R g := second i
      let v : Lattice R g := cycle (2*(i+1)+1)
      let w : Lattice R g := second (i+1)
      have hU : transvection u 1 ∈ G := second_mem oddChain i (by omega)
      have hV : transvection v 1 ∈ G := standard_mem oddChain _ (by omega) (by omega)
      have hW : transvection w 1 ∈ G := second_mem oddChain (i+1) hd
      have hc : coxeter u v w ∈ G := G.mul_mem (G.mul_mem hU hV) hW
      obtain ⟨huv, hvw⟩ := gap_pairs (R := R) i hd
      exact ⟨_, G.mul_mem (G.mul_mem (G.pow_mem hc 4) (G.pow_mem (G.inv_mem hU) 2))
        (G.pow_mem (G.inv_mem hW) 2), adjacent_root u v w huv hvw (seconds_pair i (i+1))⟩
    | succ d ih =>
      obtain ⟨e, heG, he⟩ := ih (by omega)
      let k := i + 1 + d
      have hk : k + 1 < g := by dsimp [k]; omega
      let u : Lattice R g := second k
      let v : Lattice R g := cycle (2*(k+1)+1)
      let w : Lattice R g := second (k+1)
      let P := exchange u v w
      have hU : transvection u 1 ∈ G := second_mem oddChain k (by omega)
      have hV : transvection v 1 ∈ G := standard_mem oddChain _ (by omega) (by omega)
      have hW : transvection w 1 ∈ G := second_mem oddChain (k+1) hk
      have hP : P ∈ G := G.mul_mem (G.mul_mem (G.mul_mem hV hU) hW) hV
      obtain ⟨huv, hvw⟩ := gap_pairs (R := R) k hk
      have ha : P (second i) = second i := by
        have h : pairing (second i : Lattice R g) v = 0 :=
          gap_orthogonal k i (by omega) (by dsimp [k]; omega) (by dsimp [k]; omega)
        simp [P, exchange, Equiv.Perm.mul_apply, twist_apply, h, u, w, seconds_pair]
      have hb : P (second k) = second (k+1) :=
        exchange_left u v w huv hvw (seconds_pair k (k+1))
      have hp (x y : Lattice R g) : pairing (P x) (P y) = pairing x y := by
        simp only [P, exchange, Equiv.Perm.mul_apply, twist_preserves]
      have hsub (x y : Lattice R g) : P (x-y) = P x - P y := by
        simp only [P, exchange, Equiv.Perm.mul_apply, twist_sub]
      have hsmul (t : R) (x : Lattice R g) : P (t • x) = t • P x := by
        simp only [P, exchange, Equiv.Perm.mul_apply, twist_smul]
      refine ⟨P * e * P⁻¹, G.mul_mem (G.mul_mem hP heG) (G.inv_mem hP), ?_⟩
      intro x
      have hinv : P (P⁻¹ x) = x := P.apply_symm_apply x
      have hpair (y : Lattice R g) : pairing (P⁻¹ x) y = pairing x (P y) := by
        rw [← hp (P⁻¹ x) y, hinv]
      change P (e (P⁻¹ x)) = rootAction (second i) (second (k+1)) 2 x
      rw [he, rootAction, hsub, hsub, hsmul, hsmul, hinv, hpair, hpair, ha, hb]
      rfl
  have hj' : i + 1 + (j - (i+1)) = j := by omega
  simpa only [hj'] using run (j - (i+1)) (by omega)

private lemma shortRoot_eq (i j : ℕ) (h : i % 2 = j % 2) (t : R) (x : Lattice R g) :
    shortRoot i j t x = rootAction (second i) (second j) t x := by
  by_cases hi : (i+1) % 2 = 0
  · have hj : (j+1) % 2 = 0 := by omega
    simp [shortRoot, rootAction, paperP, hi, hj]
  · have hj : (j+1) % 2 ≠ 0 := by omega
    simp [shortRoot, rootAction, paperQ, hi, hj]

private lemma shortRoot_word (oddChain : Bool) (i j : ℕ) (hij : i < j) (hj : j < g)
    (hparity : i % 2 = j % 2) :
    ∃ e ∈ monodromy R g oddChain, ∀ (m : ℤ) (x : Lattice R g),
      (e^m) x = shortRoot i j (2 * (m : R)) x := by
  obtain ⟨e, heG, he⟩ := root_word (R := R) oddChain i j hij hj
  let F := rootHom (second i : Lattice R g) (second j) (seconds_pair i j)
  have eh : e = F (Multiplicative.ofAdd 2) := Equiv.ext he
  refine ⟨e, heG, fun m x => ?_⟩
  rw [shortRoot_eq i j hparity, eh, ← map_zpow]
  change rootAction (second i) (second j) (m • (2 : R)) x = _
  rw [zsmul_eq_mul, mul_comm (m : R)]

private lemma odd_prefix (i : ℕ) :
    (∑ k ∈ Finset.range (i+1), (cycle (2*k+1) : Lattice R g)) = first i := by
  induction i with
  | zero => simp [cycle]
  | succ i ih => rw [Finset.sum_range_succ, ih, gap_cycle]; abel

private lemma paper_basis (i : ℕ) :
    ((i+1) % 2 ≠ 0 → (paperP i : Lattice R g) =
      ∑ k ∈ Finset.range (i+1), cycle (2*k+1)) ∧
    ((i+1) % 2 ≠ 0 → (paperQ i : Lattice R g) = cycle (2*(i+1))) ∧
    ((i+1) % 2 = 0 → (paperP i : Lattice R g) = cycle (2*(i+1))) ∧
    ((i+1) % 2 = 0 → (paperQ i : Lattice R g) =
      -(∑ k ∈ Finset.range (i+1), cycle (2*k+1))) := by
  simp only [odd_prefix, second_cycle, paperP, paperQ]
  exact ⟨fun h => if_neg h, fun h => if_neg h, fun h => if_pos h, fun h => if_pos h⟩

private lemma odd_radical_relation :
    (∑ k ∈ Finset.range (g+1), (cycle (2*k+1) : Lattice R g)) = 0 := by
  rw [odd_prefix]
  funext k
  have h : k.val ≠ g := k.isLt.ne
  simp [first, h]

private lemma paper_root_coordinates (i j k : Fin g) (h : i.val % 2 = j.val % 2)
    (t : R) (x : Lattice R g) :
    shortRoot i.val j.val t x k =
      ((x k).1, (x k).2 - (if k = i then t * (x j).1 else 0) -
        (if k = j then t * (x i).1 else 0)) := by
  rw [shortRoot_eq _ _ h]
  unfold rootAction
  rw [pair_second x j, pair_second x i]
  apply Prod.ext
  · simp [second]
  · simp [second, Fin.val_inj, mul_ite]

end

section

private def ratInts : Subring ℚ := (Int.castRingHom ℚ).range

private def integral {g : ℕ} (x : Lattice ℚ g) : Prop :=
  ∀ k, (x k).1 ∈ ratInts ∧ (x k).2 ∈ ratInts

private lemma integral_first {g : ℕ} (i : ℕ) : integral (first i : Lattice ℚ g) := by
  intro k
  change (if k.val = i then (1 : ℚ) else 0) ∈ ratInts ∧ (0 : ℚ) ∈ ratInts
  split <;> constructor <;> first | exact ratInts.one_mem | exact ratInts.zero_mem

private lemma integral_second {g : ℕ} (i : ℕ) : integral (second i : Lattice ℚ g) := by
  intro k
  change (0 : ℚ) ∈ ratInts ∧ (if k.val = i then (1 : ℚ) else 0) ∈ ratInts
  split <;> constructor <;> first | exact ratInts.one_mem | exact ratInts.zero_mem

private lemma integral_zero {g : ℕ} : integral (0 : Lattice ℚ g) :=
  fun _ => ⟨ratInts.zero_mem, ratInts.zero_mem⟩

private lemma integral_sub {g : ℕ} {x y : Lattice ℚ g} (hx : integral x) (hy : integral y) :
    integral (x-y) := fun k => ⟨ratInts.sub_mem (hx k).1 (hy k).1, ratInts.sub_mem (hx k).2 (hy k).2⟩

private lemma integral_smul {g : ℕ} {x : Lattice ℚ g} {t : ℚ}
    (hx : integral x) (ht : t ∈ ratInts) :
    integral (t • x) := fun k => ⟨ratInts.mul_mem ht (hx k).1, ratInts.mul_mem ht (hx k).2⟩

private lemma integral_cycle {g : ℕ} (i : ℕ) : integral (cycle i : Lattice ℚ g) := by
  unfold cycle
  split
  · exact integral_second _
  · apply integral_sub (integral_first _)
    split
    · exact integral_zero
    · exact integral_first _

private lemma integral_pairing {g : ℕ} {x y : Lattice ℚ g} (hx : integral x) (hy : integral y) :
    pairing x y ∈ ratInts := by
  apply ratInts.sum_mem
  intro k _
  exact ratInts.sub_mem (ratInts.mul_mem (hx k).1 (hy k).2) (ratInts.mul_mem (hx k).2 (hy k).1)

private def integralStabilizer (g : ℕ) : Subgroup (Equiv.Perm (Lattice ℚ g)) where
  carrier := {e | (∀ x, integral x → integral (e x)) ∧
                    (∀ x, integral x → integral (e⁻¹ x))}
  one_mem' := ⟨fun _ hx => hx, fun _ hx => hx⟩
  mul_mem' := fun ha hb => ⟨fun _ hx => ha.1 _ (hb.1 _ hx), fun _ hx => by
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
    exact hb.2 _ (ha.2 _ hx)⟩
  inv_mem' := fun ha => ⟨ha.2, by simpa only [inv_inv] using ha.1⟩

private lemma integral_mono (g : ℕ) (oddChain : Bool) :
    monodromy ℚ g oddChain ≤ integralStabilizer g := by
  rw [monodromy, Subgroup.closure_le]
  rintro e ⟨k, _, _, he⟩
  have he' : e = transvection (cycle k) 1 := Equiv.ext he
  subst e
  have hk : integral (cycle k : Lattice ℚ g) := integral_cycle k
  constructor
  · intro x hx
    rw [twist_apply]
    exact integral_sub hx (integral_smul hk (ratInts.mul_mem ratInts.one_mem (integral_pairing hx hk)))
  · intro x hx
    rw [twist_inv_apply]
    exact integral_sub hx (integral_smul hk (ratInts.mul_mem (ratInts.neg_mem ratInts.one_mem)
      (integral_pairing hx hk)))

private lemma rational_obstruction (w : Equiv.Perm (Lattice ℚ 3)) (hw : w ∈ monodromy ℚ 3 false) :
    ∃ x : Lattice ℚ 3, w x ≠ shortRoot 0 2 (2 * (1 / 4)) x := by
  let x : Lattice ℚ 3 := first 0
  let j : Fin 3 := 2
  refine ⟨x, fun he => ?_⟩
  have hW : w ∈ integralStabilizer 3 := integral_mono 3 false hw
  have hX : integral x := integral_first 0
  have hy := (hW.1 x hX j).2
  have hcoord := paper_root_coordinates (0 : Fin 3) j j (by decide) (2*(1/4)) x
  have hv : (shortRoot 0 2 (2*(1/4)) x j).2 = -(1/2) := by
    change (shortRoot (0 : Fin 3).val j.val (2*(1/4)) x j).2 = _
    rw [hcoord]
    norm_num [x, j, first, second]
  rw [he, hv] at hy
  obtain ⟨z, hz⟩ := hy
  change (z : ℚ) = -(1/2) at hz
  have hmul : 2 * (z : ℚ) = -1 := by linarith
  have hz' : 2 * z = -1 := by exact_mod_cast hmul
  omega

end

theorem OMA.solution : type_of% @OMA.S_mo_403315.main := by
  constructor
  · intro R _ g oddChain i j hij hj hparity
    exact shortRoot_word (R := R) oddChain i j hij hj hparity
  · exact rational_obstruction
