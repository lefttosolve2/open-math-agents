import OMAStatements.S_mo_59855
import Mathlib.Algebra.MvPolynomial.Division

namespace OMA.S_mo_59855
open MvPolynomial Matrix

abbrev Cub (n : ℕ) (E : Type) := (Fin n → Bool) → E
noncomputable def dc {E : Type} [AddCommGroup E] [Module R E] :
    {n : ℕ} → (Fin n → Fin 4) → Cub n E → Cub n E
  | 0, _, _ => 0
  | _+1, v, g => fun b => if b 0 then
      (X (v 0) : R) • g (Fin.cons false (Fin.tail b)) -
        dc (Fin.tail v) (fun a => g (Fin.cons true a)) (Fin.tail b)
    else dc (Fin.tail v) (fun a => g (Fin.cons false a)) (Fin.tail b)
@[simp] lemma dc_false {E : Type} [AddCommGroup E] [Module R E] {n : ℕ}
    (v : Fin (n+1) → Fin 4) (g : Cub (n+1) E) (b : Fin n → Bool) :
    dc v g (Fin.cons false b) = dc (Fin.tail v) (fun a => g (Fin.cons false a)) b := by simp [dc]
@[simp] lemma dc_true {E : Type} [AddCommGroup E] [Module R E] {n : ℕ}
    (v : Fin (n+1) → Fin 4) (g : Cub (n+1) E) (b : Fin n → Bool) :
    dc v g (Fin.cons true b) = (X (v 0) : R) • g (Fin.cons false b) -
        dc (Fin.tail v) (fun a => g (Fin.cons true a)) b := by simp [dc]
lemma cub_ext {E : Type} {n : ℕ} {g g' : Cub (n+1) E}
    (hf : ∀ b, g (Fin.cons false b) = g' (Fin.cons false b))
    (ht : ∀ b, g (Fin.cons true b) = g' (Fin.cons true b)) : g = g' := by
  funext b
  rw [← Fin.cons_self_tail b]
  cases b 0
  · exact hf _
  · exact ht _
lemma dc_comm {E F : Type} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    {n : ℕ} (v : Fin n → Fin 4) (g : Cub n E) (T : E →+ F)
    (hT : ∀ i p, T ((X (v i) : R) • p) = (X (v i) : R) • T p) :
    dc v (fun a => T (g a)) = fun a => T (dc v g a) := by
  induction n with
  | zero => funext b; simp [dc]
  | succ n ih =>
    apply cub_ext
    · intro b
      simp only [dc_false]
      exact congrFun (ih (Fin.tail v) _ (fun i => hT i.succ)) b
    · intro b
      simp only [dc_true, map_sub, hT]
      rw [congrFun (ih (Fin.tail v) _ (fun i => hT i.succ)) b]
lemma dc_lin {E F : Type} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    {n : ℕ} (v : Fin n → Fin 4) (g : Cub n E) (T : E →ₗ[R] F) :
    dc v (fun a => T (g a)) = fun a => T (dc v g a) :=
  dc_comm v g T.toAddMonoidHom (fun i p => T.map_smul (X (v i)) p)
lemma dc_sub {E : Type} [AddCommGroup E] [Module R E] {n : ℕ}
    (v : Fin n → Fin 4) (g h : Cub n E) : dc v (g-h) = dc v g - dc v h := by
  induction n with
  | zero => simp [dc]
  | succ n ih =>
    apply cub_ext
    · intro b
      simp only [dc_false, Pi.sub_apply]
      exact congrFun (ih (Fin.tail v) (fun a => g (Fin.cons false a))
          (fun a => h (Fin.cons false a))) b
    · intro b
      simp only [dc_true, Pi.sub_apply, smul_sub]
      rw [show (fun a => g (Fin.cons true a) - h (Fin.cons true a)) =
        (fun a => g (Fin.cons true a)) - (fun a => h (Fin.cons true a)) by rfl, ih]
      simp only [Pi.sub_apply]
      abel
lemma dc_smul {E : Type} [AddCommGroup E] [Module R E] {n : ℕ}
    (v : Fin n → Fin 4) (g : Cub n E) (r : R) : dc v (r • g) = r • dc v g :=
  dc_lin v g ((Algebra.lsmul R R E) r)
lemma dc_sq {E : Type} [AddCommGroup E] [Module R E] {n : ℕ}
    (v : Fin n → Fin 4) (g : Cub n E) : dc v (dc v g) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply cub_ext
    · intro b
      simpa only [dc_false, Pi.zero_apply] using congrFun (ih (Fin.tail v) (fun a => g (Fin.cons false a))) b
    · intro b
      simp only [dc_true, dc_false]
      rw [show (fun a => (X (v 0) : R) • g (Fin.cons false a) - dc (Fin.tail v) (fun a => g (Fin.cons true a)) a) =
        (X (v 0) : R) • (fun a => g (Fin.cons false a)) - dc (Fin.tail v) (fun a => g (Fin.cons true a)) by rfl,
        dc_sub, ih, dc_smul]
      simp

noncomputable abbrev ex (i : Fin 4) : Fin 4 →₀ ℕ := Finsupp.single i 1
noncomputable def dv (i : Fin 4) : R →+ R where
  toFun p := p.divMonomial (ex i)
  map_zero' := by simp
  map_add' p q := add_divMonomial p q _
@[simp] lemma dv_X (i : Fin 4) (p : R) : dv i (X i * p) = p := by
  change (X i * p).divMonomial (Finsupp.single i 1) = p
  simp
lemma ex_le (i : Fin 4) (e : Fin 4 →₀ ℕ) : ex i ≤ e ↔ 1 ≤ e i := by
  simp [ex, Finsupp.single_le_iff]
lemma dv_comm (i j : Fin 4) (h : i ≠ j) (p : R) : dv i (X j * p) = X j * dv i p := by
  ext e
  change coeff e ((X j * p).divMonomial (ex i)) = coeff e (X j * p.divMonomial (ex i))
  rw [coeff_divMonomial]
  by_cases he : ex j ≤ e
  · obtain ⟨a,ha⟩ := exists_add_of_le he
    rw [ha, ← add_left_comm, coeff_X_mul, coeff_X_mul, coeff_divMonomial]
  · have hz : e j = 0 := by rw [ex_le] at he; omega
    simp [coeff_X_mul', hz, ex, h]
noncomputable def cut (i : Fin 4) : R →+ R := AddMonoidHom.id R -
  ((Algebra.lsmul R R R (X i : R)).toAddMonoidHom.comp (dv i))
lemma cut_eq (i : Fin 4) (p : R) : cut i p = p - X i * dv i p := rfl
lemma cut_comm (i j : Fin 4) (h : i ≠ j) (p : R) : cut i (X j * p) = X j * cut i p := by
  simp only [cut_eq, dv_comm i j h, mul_sub]
  ring
lemma cut_coeff (i : Fin 4) (p : R) (e : Fin 4 →₀ ℕ) :
    coeff e (cut i p) = if e i = 0 then coeff e p else 0 := by
  rw [cut_eq, coeff_sub]
  by_cases he : ex i ≤ e
  · obtain ⟨a,rfl⟩ := exists_add_of_le he
    simp [dv]
  · have hi : e i = 0 := by rw [ex_le] at he; omega
    simp [hi, coeff_X_mul']
noncomputable def join {E : Type} {n : ℕ} (a b : Cub n E) : Cub (n+1) E := fun u =>
  if u 0 then b (Fin.tail u) else a (Fin.tail u)
@[simp] lemma join_left {E : Type} {n : ℕ} (a b : Cub n E) (u : Fin n → Bool) :
    join a b (Fin.cons false u) = a u := by simp [join]
@[simp] lemma join_right {E : Type} {n : ℕ} (a b : Cub n E) (u : Fin n → Bool) :
    join a b (Fin.cons true u) = b u := by simp [join]
lemma exact_cub {n : ℕ} (v : Fin n → Fin 4) (hv : Function.Injective v) (g : Cub n R)
    (hg : dc v g = 0) (ht : ∀ e : Fin 4 →₀ ℕ, (∀ j, e (v j) = 0) → coeff e (g (fun _ => true)) = 0) :
    ∃ h, dc v h = g := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    funext b
    have hb : b = fun _ => true := by funext j; exact Fin.elim0 j
    rw [hb]
    change 0 = _
    symm
    ext e
    simpa using ht e (fun j => Fin.elim0 j)
  | succ n ih =>
    let a : Cub n R := fun u => g (Fin.cons false u)
    let b : Cub n R := fun u => g (Fin.cons true u)
    let i := v 0
    let v' := Fin.tail v
    have hv' : Function.Injective v' := fun j k hj => Fin.succ_injective _ (hv hj)
    have hin : ∀ j, i ≠ v' j := by
      intro j hj
      exact Fin.succ_ne_zero j (hv hj.symm)
    have hb : ∀ u, dc v' b u = X i * a u := by
      intro u
      have he := congrFun hg (Fin.cons true u)
      exact (sub_eq_zero.mp (by simpa only [dc_true, Pi.zero_apply, smul_eq_mul] using he)).symm
    have hd := dc_comm v' b (dv i) (fun j p => dv_comm i (v' j) (hin j) p)
    have hc := dc_comm v' b (cut i) (fun j p => cut_comm i (v' j) (hin j) p)
    have hp : dc v' (fun u => dv i (b u)) = a := by
      rw [hd]
      funext u
      rw [hb, dv_X]
    have hq : dc v' (fun u => cut i (b u)) = 0 := by
      rw [hc]
      funext u
      simp [hb, cut_eq]
    obtain ⟨l,hl⟩ := ih v' hv' (fun u => cut i (b u)) hq (by
      intro e he
      rw [cut_coeff]
      split_ifs with h₀
      · have hb' : Fin.cons true (fun _ : Fin n => true) = fun _ => true := by
          funext j
          refine Fin.cases ?_ (fun _ => ?_) j <;> simp
        change coeff e (g (Fin.cons true fun _ => true)) = 0
        rw [hb']
        apply ht e
        exact Fin.cases h₀ he
      · rfl)
    refine ⟨join (fun u => dv i (b u)) (-l), ?_⟩
    apply cub_ext
    · intro u
      simpa only [dc_false, join_left] using congrFun hp u
    · intro u
      simp only [dc_true, join_left, join_right, smul_eq_mul]
      have hn : dc v' (-l) = - dc v' l := by simpa using dc_smul v' l (-1 : R)
      change X i * dv i (b u) - dc v' (-l) u = b u
      rw [hn, hl]
      change X i * dv i (b u) - -(cut i (b u)) = b u
      rw [cut_eq]
      ring

abbrev omegaV : Fin 4 → Fin 4 := id
lemma exact_vec_cub {k : ℕ} (g : Cub 4 (Fin k → R)) (h : dc omegaV g = 0)
    (hc : ∀ j, coeff 0 (g (fun _ => true) j) = 0) : ∃ u, dc omegaV u = g := by
  classical
  have h' (j : Fin k) : ∃ u, dc omegaV u = fun b => g b j := by
    apply exact_cub omegaV Function.injective_id
    · have hp := dc_lin omegaV g (LinearMap.proj j)
      change dc omegaV (fun b => g b j) = (fun b => dc omegaV g b j) at hp
      rw [hp, h]
      rfl
    · intro e he
      have hzero : e = 0 := Finsupp.ext fun i => he i
      simpa [hzero] using hc j
  choose u hu using h'
  refine ⟨fun b j => u j b, ?_⟩
  funext b j
  have he := congrFun (dc_lin omegaV (fun b j => u j b) (LinearMap.proj j)) b
  exact he.symm.trans (congrFun (hu j) b)

abbrev wt : Fin 4 → ℤ := fun _ => 1
abbrev WH (p : R) (t : ℤ) := IsWeightedHomogeneous wt p t
noncomputable abbrev P (r : ℤ) := weightedHomogeneousComponent (R := ℂ) wt r
lemma P_id {p : R} {r : ℤ} (h : WH p r) : P r p = p := by
  ext e
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with he
  · rfl
  · exact (h.coeff_eq_zero e he).symm
lemma P_mul {p q : R} {r t : ℤ} (h : WH p r) : P t (p*q) = p * P (t-r) q := by
  classical
  ext e
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  by_cases he : Finsupp.weight wt e = t
  · rw [if_pos he]
    apply Finset.sum_congr rfl
    intro ab hab
    have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases hp : coeff ab.1 p = 0
    · simp [hp]
    · have hh := h hp
      rw [← ha, map_add, hh] at he
      rw [coeff_weightedHomogeneousComponent, if_pos (by omega)]
  · rw [if_neg he, Finset.sum_eq_zero]
    intro ab hab
    have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases hp : coeff ab.1 p = 0
    · simp [hp]
    · have hh := h hp
      rw [← ha, map_add, hh] at he
      rw [coeff_weightedHomogeneousComponent, if_neg (by omega), mul_zero]
lemma dotP {n : ℕ} (a u : Fin n → R) (s : Fin n → ℤ) (t r : ℤ)
    (h : ∀ j, WH (a j) (s j - r)) :
    P (t-r) (dotProduct a u) = dotProduct a (fun j => P (t - s j) (u j)) := by
  simp only [dotProduct, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [P_mul (h j), show t-r-(s j-r) = t-s j by omega]
lemma dotP_zero {n : ℕ} (a u : Fin n → R) (s : Fin n → ℤ) (t : ℤ)
    (h : ∀ j, WH (a j) (s j)) :
    P t (dotProduct a u) = dotProduct a (fun j => P (t - s j) (u j)) := by
  simpa using dotP a u s t 0 (by simpa using h)
lemma coeff_d_zero {p : R} {t : ℤ} (h : WH p t) (ht : 0 < t) :
    coeff 0 p = 0 := h.coeff_eq_zero 0 (by simpa using ne_of_lt ht)
lemma const_mulvec {k l : ℕ} (d : Matrix (Fin k) (Fin l) R)
    (hd : ∀ j k, coeff 0 (d j k) = 0) (p : Fin l → R) (j : Fin k) :
    coeff 0 (d.mulVec p j) = 0 := by
  have h' (j k) : constantCoeff (d j k) = 0 := hd j k
  change constantCoeff (d.mulVec p j) = 0
  simp [Matrix.mulVec, dotProduct, h']
lemma liftvec {k l : ℕ} (d : Matrix (Fin k) (Fin l) R)
    (s : Fin k → ℤ) (s' : Fin l → ℤ) (t : ℤ) (f : Fin k → R)
    (hd : ∀ j k, WH (d j k) (s' k - s j))
    (hf : ∀ j, WH (f j) (t - s j))
    (h : ∃ u, d.mulVec u = f) :
    ∃ u, d.mulVec u = f ∧ ∀ j, WH (u j) (t-s' j) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun j => P (t-s' j) (u j), ?_, fun j => weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  funext j
  change dotProduct (d j) _ = _
  rw [← dotP (d j) u s' t (s j) (hd j)]
  change P (t-s j) (d.mulVec u j) = _
  rw [hu, P_id (hf j)]
lemma liftdot {k : ℕ} (a : Fin k → R) (s : Fin k → ℤ) (t : ℤ) (f : R)
    (ha : ∀ j, WH (a j) (s j))
    (hf : WH f t) (h : ∃ u, dotProduct a u = f) :
    ∃ u, dotProduct a u = f ∧ ∀ j, WH (u j) (t-s j) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun j => P (t-s j) (u j), ?_, fun j => weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  rw [← dotP_zero a u s t ha, hu, P_id hf]
noncomputable abbrev dotLin {n : ℕ} (a : Fin n → R) : (Fin n → R) →ₗ[R] R := dotProductBilin R R a
lemma dc_wh {n : ℕ} (v : Fin n → Fin 4) (g : Cub n R) (t : ℤ)
    (hg : ∀ b, WH (g b) t) (b : Fin n → Bool) : WH (dc v g b) (t+1) := by
  induction n with
  | zero => exact isWeightedHomogeneous_zero _ _ _
  | succ n ih =>
    rw [← Fin.cons_self_tail b]
    cases b 0
    · rw [dc_false]
      exact ih _ _ (fun a => hg _) _
    · rw [dc_true, smul_eq_mul]
      apply IsWeightedHomogeneous.sub _ (ih _ _ (fun a => hg _) _)
      simpa only [add_comm] using (isWeightedHomogeneous_X ℂ wt (v 0)).mul (hg (Fin.cons false (Fin.tail b)))
lemma dc_ideal {n : ℕ} (v : Fin n → Fin 4) (I : Ideal R) (f : R)
    (hf : ∀ i, X i * f ∈ I) (b : Fin n → Bool) : dc v (fun _ => f) b ∈ I := by
  induction n with
  | zero => exact I.zero_mem
  | succ n ih =>
    rw [← Fin.cons_self_tail b]
    cases b 0
    · rw [dc_false]
      exact ih _ _
    · rw [dc_true, smul_eq_mul]
      exact I.sub_mem (hf _) (ih _ _)
def ones {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ j, (b j).toNat
lemma ones_cons {n : ℕ} (c : Bool) (b : Fin n → Bool) : ones (Fin.cons c b) = c.toNat + ones b := by
  simp [ones, Fin.sum_univ_succ]
lemma ones_le {n : ℕ} (b : Fin n → Bool) : ones b ≤ n := by
  calc
    ones b ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => by cases b i <;> decide
    _ = n := by simp
lemma dc_sparse {E : Type} [AddCommGroup E] [Module R E] {n : ℕ}
    (v : Fin n → Fin 4) (g : Cub n E) (k : ℕ) (hg : ∀ b, ones b < k → g b = 0)
    (b : Fin n → Bool) (hb : ones b < k+1) : dc v g b = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    revert hb
    rw [← Fin.cons_self_tail b]
    cases b 0
    · intro hb
      rw [dc_false]
      have hh : ones (Fin.tail b) < k+1 := by simpa [ones_cons] using hb
      exact ih _ _ k (fun a ha => hg _ (by simpa [ones_cons] using ha)) _ hh
    · intro hb
      rw [dc_true]
      have hh : ones (Fin.tail b) < k := by simp [ones_cons] at hb; omega
      have hfalse := hg (Fin.cons false (Fin.tail b)) (by simpa [ones_cons] using hh)
      have htrue : dc (Fin.tail v) (fun a => g (Fin.cons true a)) (Fin.tail b) = 0 := by
        apply ih _ _ (k-1) _ _ (by omega)
        intro a ha
        apply hg
        simp [ones_cons]
        omega
      rw [hfalse, htrue, smul_zero, sub_zero]
lemma dc_bottom {n : ℕ} (v : Fin n → Fin 4) (g : Cub n R) : dc v g (fun _ => false) = 0 := by
  apply dc_sparse v g 0 (fun _ h => (Nat.not_lt_zero _ h).elim)
  simp [ones]

set_option maxHeartbeats 2000000 in
lemma ascend {E : Type} [AddCommGroup E] [Module R E] {k l : ℕ}
    (e : (Fin k → R) →ₗ[R] E) (d : Matrix (Fin k) (Fin l) R)
    (hex : Function.Exact d.mulVec e) (s : Fin k → ℤ) (s' : Fin l → ℤ)
    (t : ℤ) (q : ℕ) (h : Cub 4 E) (g : Cub 4 (Fin k → R))
    (hd : ∀ j k, WH (d j k) (s' k-s j))
    (he : (fun b => e (g b)) = dc omegaV h)
    (hg : ∀ b j, WH (g b j) (t-s j)) (gs : ∀ b, ones b < q → g b = 0) :
    ∃ u : Cub 4 (Fin l → R), (fun b => d.mulVec (u b)) = dc omegaV g ∧
      (∀ b j, WH (u b j) (t+1-s' j)) ∧ (∀ b, ones b < q+1 → u b = 0) := by
  classical
  have hu (b : Fin 4 → Bool) : ∃ u, d.mulVec u = dc omegaV g b ∧
      (∀ j, WH (u j) (t+1-s' j)) ∧ (ones b < q+1 → u = 0) := by
    by_cases hb : ones b < q+1
    · refine ⟨0, ?_, fun j => isWeightedHomogeneous_zero _ _ _, fun _ => rfl⟩
      rw [dc_sparse omegaV g q gs b hb, Matrix.mulVec_zero]
    · have hm : ∃ u, d.mulVec u = dc omegaV g b := by
        apply (hex _).1
        have ec := dc_lin omegaV g e
        rw [he, dc_sq] at ec
        exact (congrFun ec b).symm
      obtain ⟨u,hu,hw⟩ := liftvec d s s' (t+1) (dc omegaV g b) hd (by
        intro j
        have ec := congrFun (dc_lin omegaV g (LinearMap.proj j)) b
        change dc omegaV (fun a => g a j) b = dc omegaV g b j at ec
        rw [← ec, show t+1-s j = (t-s j)+1 by omega]
        exact dc_wh omegaV (fun a => g a j) _ (fun a => hg a j) b) hm
      exact ⟨u,hu,hw,fun h => (hb h).elim⟩
  choose u hu hw hs using hu
  exact ⟨u, funext hu, hw, hs⟩

set_option maxHeartbeats 2000000 in
lemma peel {E : Type} [AddCommGroup E] [Module R E] {k l : ℕ}
    (e : (Fin k → R) →ₗ[R] E) (d : Matrix (Fin k) (Fin l) R)
    (hex : Function.Exact d.mulVec e) (g : Cub 4 (Fin k → R)) (h : Cub 4 (Fin l → R))
    (he : (fun b => d.mulVec (h b)) = dc omegaV g) (hh : dc omegaV h = 0)
    (hd : ∀ j k, coeff 0 (d j k) = 0)
    (gc : ∀ j, coeff 0 (g (fun _ => true) j) = 0)
    (hc : ∀ j, coeff 0 (h (fun _ => true) j) = 0) :
    ∃ u : Cub 4 (Fin k → R), dc omegaV u = 0 ∧
      (fun b => e (u b)) = (fun b => e (g b)) ∧
      (∀ j, coeff 0 (u (fun _ => true) j) = 0) := by
  obtain ⟨p,hp⟩ := exact_vec_cub h hh hc
  refine ⟨g - (fun b => d.mulVec (p b)), ?_, ?_, ?_⟩
  · have hP := dc_lin omegaV p d.mulVecLin
    change dc omegaV (fun b => d.mulVec (p b)) = (fun b => d.mulVec (dc omegaV p b)) at hP
    rw [hp] at hP
    rw [dc_sub, hP, he, sub_self]
  · funext b
    change e (g b - d.mulVec (p b)) = e (g b)
    rw [map_sub, hex.apply_apply_eq_zero, sub_zero]
  · intro j
    change coeff 0 (g (fun _ => true) j - d.mulVec (p (fun _ => true)) j) = 0
    rw [coeff_sub, gc, const_mulvec d hd, sub_zero]

set_option maxHeartbeats 3000000 in
lemma no_socle (I : Ideal R) (f : R) (r : ℤ) (hr : HasCMRegularity I r)
    (hf : WH f r) (hm : ∀ j, X j * f ∈ I) : f ∈ I := by
  classical
  obtain ⟨n,s,a,d,hrange,ha,he,hex,hd,hreg⟩ := hr
  let E := fun i => Fin (n i) → R
  let D := fun i => (d i).mulVecLin
  let e := dotLin a
  let F : Cub 4 R := fun _ => f
  have hbound (i : ℕ) (j : Fin (n i)) : s i j ≤ r+i := by
    have h := hreg.2 (show s i j - (i : ℤ) ∈ {t | ∃ i j, t = s i j - (i : ℤ)} from ⟨i,j,rfl⟩)
    omega
  have hu (b : Fin 4 → Bool) : ∃ u : E 0, e u = dc omegaV F b ∧
      (∀ j, WH (u j) (r+1-s 0 j)) ∧ (ones b < 1 → u = 0) := by
    by_cases hb : ones b < 1
    · refine ⟨0, ?_, fun j => isWeightedHomogeneous_zero _ _ _, fun _ => rfl⟩
      rw [e.map_zero, dc_sparse omegaV F 0 (fun _ h => (Nat.not_lt_zero _ h).elim) b hb]
    · have hi : dc omegaV F b ∈ (I : Set R) := dc_ideal omegaV I f hm b
      obtain ⟨u,hu,hw⟩ := liftdot a (s 0) (r+1) _ ha (dc_wh omegaV F r (fun _ => hf) b)
        (by rw [← hrange] at hi; exact hi)
      exact ⟨u,hu,hw,fun h => (hb h).elim⟩
  choose g0 hg0 hw0 hs0 using hu
  obtain ⟨g1,hg1,hw1,hs1⟩ := ascend e (d 0) he (s 0) (s 1) (r+1) 1 F g0
    (fun j k => (hd 0 j k).2) (funext hg0) hw0 hs0
  obtain ⟨g2,hg2,hw2,hs2⟩ := ascend (D 0) (d 1) (hex 0) (s 1) (s 2) (r+1+1) 2 g0 g1
    (fun j k => (hd 1 j k).2) hg1 hw1 hs1
  obtain ⟨g3,hg3,hw3,hs3⟩ := ascend (D 1) (d 2) (hex 1) (s 2) (s 3) (r+1+1+1) 3 g1 g2
    (fun j k => (hd 2 j k).2) hg2 hw2 hs2
  have hclose : dc omegaV g3 = 0 := by
    funext b
    exact dc_sparse omegaV g3 4 hs3 b (by have := ones_le b; omega)
  obtain ⟨u2,hu2,he2,hc2⟩ := peel (D 1) (d 2) (hex 1) g2 g3 hg3 hclose
    (fun j k => (hd 2 j k).1)
    (fun j => coeff_d_zero (hw2 _ j) (by have := hbound 2 j; omega))
    (fun j => coeff_d_zero (hw3 _ j) (by have := hbound 3 j; omega))
  obtain ⟨u1,hu1,he1,hc1⟩ := peel (D 0) (d 1) (hex 0) g1 u2 (he2.trans hg2) hu2
    (fun j k => (hd 1 j k).1)
    (fun j => coeff_d_zero (hw1 _ j) (by have := hbound 1 j; omega)) hc2
  obtain ⟨u0,hu0,he0,hc0⟩ := peel e (d 0) he g0 u1 (he1.trans hg1) hu1
    (fun j k => (hd 0 j k).1)
    (fun j => coeff_d_zero (hw0 _ j) (by have := hbound 0 j; omega)) hc1
  obtain ⟨p,hp⟩ := exact_vec_cub u0 hu0 hc0
  have hfin := dc_lin omegaV p e
  rw [hp, he0, funext hg0] at hfin
  let b : Fin 3 → Bool := fun _ => false
  have hZ := congrFun hfin (Fin.cons true b)
  simp only [dc_true, smul_eq_mul] at hZ
  rw [show dc (Fin.tail omegaV) (fun a => e (p (Fin.cons true a))) b = 0 from dc_bottom _ _,
    show dc (Fin.tail omegaV) (fun a => F (Fin.cons true a)) b = 0 from dc_bottom _ _,
    sub_zero, sub_zero] at hZ
  have hEq : e (p (Fin.cons false b)) = f := mul_left_cancel₀ (X_ne_zero _) hZ
  change f ∈ (I : Set R)
  rw [← hEq, ← hrange]
  exact ⟨_, rfl⟩

noncomputable abbrev x : R := X 0
noncomputable abbrev y : R := X 1
noncomputable abbrev z : R := X 2
noncomputable abbrev w : R := X 3
abbrev A₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-1,0;0,0]
abbrev B₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;-1,0]
abbrev C₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
abbrev D₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;0,1]
noncomputable abbrev J := maximalMinorIdeal A₀ B₀ C₀ D₀
abbrev col (j : Fin 4) : Fin 2 ⊕ Fin 2 := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] j
lemma col_inj : Function.Injective col := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [col]
lemma col_surj : Function.Surjective col := by
  rintro (a | a) <;> fin_cases a
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
noncomputable def M₀ : Matrix (Fin 2) (Fin 4) R := !![x+z,0,y,-z;w,x,0,y-w]
noncomputable def M₁ : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) R :=
    Matrix.fromCols
      (Matrix.of fun i j => (if i = j then x else 0) - MvPolynomial.C (A₀ i j) * z - MvPolynomial.C (B₀ i j) * w)
      (Matrix.of fun i j => (if i = j then y else 0) - MvPolynomial.C (C₀ i j) * z - MvPolynomial.C (D₀ i j) * w)
lemma col_vals (i : Fin 2) (a : Fin 4) : M₁ i (col a) = M₀ i a := by
  fin_cases i <;> fin_cases a <;> norm_num [M₁, col, Matrix.fromCols, M₀, sub_eq_add_neg]
set_option maxHeartbeats 2000000 in
lemma J_def : J = Ideal.span (Set.range fun e : Fin 2 ↪ Fin 4 =>
    (M₀.submatrix id e).det) := by
  classical
  let E := Equiv.ofBijective col ⟨col_inj,col_surj⟩
  change Ideal.span (Set.range fun e : Fin 2 ↪ (Fin 2 ⊕ Fin 2) => (M₁.submatrix id e).det) = _
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨e.trans E.symm.toEmbedding, ?_⟩
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    change M₀ i (E.symm (e j)) = M₁ i (e j)
    have he : col (E.symm (e j)) = e j := E.apply_symm_apply _
    rw [← col_vals, he]
  · rintro ⟨e,rfl⟩
    refine ⟨e.trans E.toEmbedding, ?_⟩
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    exact col_vals i (e j)
lemma getMinor (a b : Fin 4) (h : a ≠ b) :
    M₀ 0 a * M₀ 1 b - M₀ 0 b * M₀ 1 a ∈ J := by
  classical
  let e : Fin 2 ↪ Fin 4 := ⟨![a,b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  rw [J_def]
  apply Ideal.subset_span
  refine ⟨e, ?_⟩
  change (M₀.submatrix id e).det = _
  rw [Matrix.det_fin_two]
  rfl
lemma socleMem (i : Fin 4) : X i * (x*w) ∈ J := by
  have h₁ := getMinor 0 1 (by decide)
  have h₂ := getMinor 0 2 (by decide)
  have h₃ := getMinor 0 3 (by decide)
  have h₄ := getMinor 1 2 (by decide)
  have h₅ := getMinor 1 3 (by decide)
  simp [M₀] at h₁ h₂ h₃ h₄ h₅
  fin_cases i
  · change x * (x*w) ∈ J
    convert J.mul_mem_left w (J.sub_mem h₁ h₅) using 1 <;> ring
  · change y * (x*w) ∈ J
    convert J.mul_mem_left w h₄ using 1 <;> ring
  · change z * (x*w) ∈ J
    convert J.mul_mem_left w h₅ using 1 <;> ring
  · change w * (x*w) ∈ J
    convert J.sub_mem (J.add_mem (J.mul_mem_left w h₄)
      (J.mul_mem_left z h₂)) (J.mul_mem_left w h₃) using 1 <;> ring
noncomputable def L (p : R) : ℂ := coeff (ex 0 + ex 3) p + coeff (ex 1 + ex 2) p
noncomputable def K : Ideal R where
  carrier := {p | ∀ q : R, L (q*p) = 0}
  zero_mem' := by simp [L]
  add_mem' := by
    rintro p r (hp : ∀ q : R, L (q*p) = 0) (hr : ∀ q : R, L (q*r) = 0) q
    change L (q * (p+r)) = 0
    rw [mul_add]
    simpa [L, coeff_add, add_add_add_comm] using congrArg₂ (· + ·) (hp q) (hr q)
  smul_mem' := by
    rintro a p (hp : ∀ q : R, L (q*p) = 0) q
    change L (q * (a*p)) = 0
    rw [← mul_assoc]
    exact hp _
set_option maxHeartbeats 3000000 in
lemma leEx : ∀ a b i j : Fin 4, ex i + ex j ≤ ex a + ex b ↔
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  simp only [Finsupp.le_def, Finsupp.add_apply, ex, Finsupp.single_apply]
  decide
lemma coeffQuad (q : R) (a b i j : Fin 4) :
    coeff (ex a + ex b) (q * ((X i : R) * X j)) =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then coeff 0 q else 0 := by
  rw [show (X i : R) * X j = monomial (ex i + ex j) 1 by
    change monomial (ex i) 1 * monomial (ex j) 1 = _
    simp [monomial_mul], coeff_mul_monomial']
  simp only [leEx, mul_one]
  split_ifs with h
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [add_comm]
  · rfl
lemma L_X_X (q : R) (i j : Fin 4) : L (q * (X i * X j)) =
    (if i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1
      then coeff 0 q else 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [L, coeffQuad] <;>
    simp [show (1 : Fin 4) ≠ 3 by decide, show (0 : Fin 4) ≠ 2 by decide]
set_option maxHeartbeats 3000000 in
lemma J_le_K : J ≤ K := by
  rw [J_def]
  apply Ideal.span_le.mpr
  rintro p ⟨e,rfl⟩
  intro q
  change L (q * (M₀.submatrix id e).det) = 0
  rw [Matrix.det_fin_two]
  change L (q * (M₀ 0 (e 0) * M₀ 1 (e 1) - M₀ 0 (e 1) * M₀ 1 (e 0))) = 0
  generalize e 0 = a
  generalize e 1 = b
  have addL (p r : R) : L (p+r) = L p + L r := by simp [L, add_add_add_comm]
  have subL (p r : R) : L (p-r) = L p - L r := by simp [L]; ring
  have negL (p : R) : L (-p) = - L p := by simp [L, add_comm]
  have zeroL : L 0 = 0 := by simp [L]
  fin_cases a <;> fin_cases b <;>
    simp [M₀, mul_add, add_mul, mul_sub, neg_mul, mul_neg, addL, subL, negL, zeroL, L_X_X]
lemma socleNonmem : x*w ∉ J := by
  intro h
  have he : L (1 * (X 0 * X 3)) = 0 := J_le_K h 1
  rw [L_X_X] at he
  norm_num at he
end OMA.S_mo_59855

open OMA.S_mo_59855 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59855.main) := by
  intro h
  have reg : HasCMRegularity J 2 := h 2 (by norm_num) A₀ B₀ C₀ D₀
  apply socleNonmem
  exact no_socle J (x*w) 2 reg
    ((isWeightedHomogeneous_X ℂ wt 0).mul (isWeightedHomogeneous_X ℂ wt 3)) socleMem
