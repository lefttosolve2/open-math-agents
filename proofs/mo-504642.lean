import OMAStatements.S_mo_504642

namespace OMA.W504642
open OMA.S_mo_504642

abbrev V := ℤ × ℤ × Bool

def fl (u : V) (i : Fin 8) : Bool := decide ((u.1 - u.2.1) % 8 = 4) && (i == 0 || i == 7)

def step (u : V) (i : Fin 8) : V :=
  (u.1 + (directions i).1, u.2.1 + (directions i).2, xor u.2.2 (fl u i))

def N (u : V) : Finset V := Finset.univ.image (step u)

def S (a b : ℤ) (c : Bool) : V ≃ V where
  toFun p := (p.1 + a, p.2.1 + b, xor p.2.2 c)
  invFun p := (p.1 - a, p.2.1 - b, xor p.2.2 c)
  left_inv p := by rcases p with ⟨x, y, s⟩; simp
  right_inv p := by rcases p with ⟨x, y, s⟩; simp

abbrev T : V ≃ V := S 1 1 false

def A : Finset V := {(1,0,false), (2,1,false), (0,2,false), (1,2,false), (2,2,false)}

theorem dir_inj : Function.Injective directions := by decide
theorem dir_ne : ∀ i, directions i ≠ (0, 0) := by decide

theorem step_inj (u : V) : Function.Injective (step u) := by
  intro i j h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : V => p.2.1) h
  simp only [step] at h1 h2
  exact dir_inj (Prod.ext (by linarith) (by linarith))

theorem card_N (u : V) : (N u).card = 8 := by
  rw [N, Finset.card_image_of_injective _ (step_inj u)]; rfl

theorem not_self (u : V) : u ∉ N u := by
  intro hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
  have h1 := congrArg Prod.fst hi
  have h2 := congrArg (fun p : V => p.2.1) hi
  simp only [step] at h1 h2
  exact dir_ne i (Prod.ext (by show (directions i).1 = 0; linarith) (by show (directions i).2 = 0; linarith))

theorem symm_N (u v : V) (h : v ∈ N u) : u ∈ N v := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  refine Finset.mem_image.2 ⟨Fin.rev i, Finset.mem_univ _, ?_⟩
  rcases u with ⟨x, y, s⟩
  fin_cases i <;> simp [step, fl, directions, Fin.rev]

abbrev R : V → V → Prop := Relation.EqvGen (fun x y : V => y ∈ N x)

theorem hstep (x y : ℤ) (s : Bool) : R (x, y, s) (x + 1, y, s) :=
  Relation.EqvGen.rel _ _ (Finset.mem_image.2 ⟨6, Finset.mem_univ _, by simp [step, fl, directions]⟩)

theorem vstep (x y : ℤ) (s : Bool) : R (x, y, s) (x, y + 1, s) :=
  Relation.EqvGen.rel _ _ (Finset.mem_image.2 ⟨4, Finset.mem_univ _, by simp [step, fl, directions]⟩)

theorem hline (x y : ℤ) (s : Bool) : R (x, y, s) (0, y, s) := by
  induction x using Int.induction_on with
  | zero => exact Relation.EqvGen.refl _
  | succ i ih => exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hstep _ _ _)) ih
  | pred i ih =>
    have := hstep (-(i:ℤ) - 1) y s
    rw [show -(i:ℤ) - 1 + 1 = -i by ring] at this
    exact Relation.EqvGen.trans _ _ _ this ih

theorem vline (y : ℤ) (s : Bool) : R (0, y, s) (0, 0, s) := by
  induction y using Int.induction_on with
  | zero => exact Relation.EqvGen.refl _
  | succ i ih => exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (vstep _ _ _)) ih
  | pred i ih =>
    have := vstep 0 (-(i:ℤ) - 1) s
    rw [show -(i:ℤ) - 1 + 1 = -i by ring] at this
    exact Relation.EqvGen.trans _ _ _ this ih

theorem toO (x y : ℤ) (s : Bool) : R (x, y, s) (0, 0, s) :=
  Relation.EqvGen.trans _ _ _ (hline x y s) (vline y s)

theorem flip : R (0, 0, false) (0, 0, true) := by
  have h1 : R (4, 0, false) (5, 1, true) :=
    Relation.EqvGen.rel _ _ (Finset.mem_image.2 ⟨7, Finset.mem_univ _, by simp [step, fl, directions]⟩)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (toO 4 0 false))
    (Relation.EqvGen.trans _ _ _ h1 (toO 5 1 true))

theorem toC (u : V) : R u (0, 0, false) := by
  rcases u with ⟨x, y, s⟩
  cases s
  · exact toO x y false
  · exact Relation.EqvGen.trans _ _ _ (toO x y true) (Relation.EqvGen.symm _ _ flip)

theorem conn (u v : V) : R u v :=
  Relation.EqvGen.trans _ _ _ (toC u) (Relation.EqvGen.symm _ _ (toC v))

theorem pres (a b : ℤ) (c : Bool) (h : (a - b) % 8 = 0) : preserves N (S a b c) := by
  intro v
  simp only [N, Finset.map_eq_image, Finset.image_image]
  congr 1
  funext i
  rcases v with ⟨x, y, s⟩
  have e : ((x + a - (y + b)) % 8 = 4) ↔ ((x - y) % 8 = 4) := by omega
  simp only [step, fl, S, Function.comp, Equiv.toEmbedding_apply, Equiv.coe_fn_mk]
  refine Prod.ext (by simp; ring) (Prod.ext (by simp; ring) ?_)
  simp [Bool.xor_comm, e]

theorem obs : obstructingEdge N ((4, 0, false) : V) (5, 1, true) := by
  unfold obstructingEdge
  refine ⟨by decide +kernel, ?_⟩
  have h1 : ∀ x ∈ N ((4, 0, false) : V), x ≠ ((5, 1, true) : V) → x ∉ N ((5, 1, true) : V) := by
    decide +kernel
  have h2 : ∀ x ∈ N ((4, 0, false) : V), ∀ y ∈ N ((5, 1, true) : V),
      x ≠ ((5, 1, true) : V) → y ≠ ((4, 0, false) : V) → y ∉ N x := by
    decide +kernel
  exact fun x hx hne => ⟨h1 x hx hne, fun y hy hy' => h2 x hx y hy hne hy'⟩

theorem Tpow (k : ℕ) (p : V) : ((T ^ k) p).1 = p.1 + k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    show ((T ^ n) p).1 + 1 = _
    rw [ih]; push_cast; ring

theorem A_le : ∀ q ∈ A, q.1 ≤ 2 := by decide +kernel

theorem sup : supportsGlider N T A := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k hk h
  have hm : (T ^ k) (2, 2, false) ∈ A := by
    rw [← h]; exact Finset.mem_map_of_mem _ (by decide +kernel)
  have := A_le _ hm
  rw [Tpow] at this
  simp at this
  omega

theorem cov (x0 y0 : ℤ) (h : ((x0, y0, false) : V) ∈ vicinity N A) (x y : ℤ) (s : Bool)
    (hr : (x - x0 - (y - y0)) % 8 = 0) :
    ∃ (B : Finset V) (S' : V ≃ V), supportsGlider N T B ∧ preserves N S' ∧
      ((x, y, s) : V) ∈ (vicinity N B).map S'.toEmbedding :=
  ⟨A, S (x - x0) (y - y0) s, sup, pres _ _ _ hr,
    Finset.mem_map.2 ⟨_, h, by simp [S]⟩⟩

theorem covAll (v : V) : ∃ (B : Finset V) (S' : V ≃ V), supportsGlider N T B ∧ preserves N S' ∧
      v ∈ (vicinity N B).map S'.toEmbedding := by
  rcases v with ⟨x, y, s⟩
  have hr : (x - y) % 8 = 0 ∨ (x - y) % 8 = 1 ∨ (x - y) % 8 = 2 ∨ (x - y) % 8 = 3 ∨
    (x - y) % 8 = 4 ∨ (x - y) % 8 = 5 ∨ (x - y) % 8 = 6 ∨ (x - y) % 8 = 7 := by omega
  rcases hr with h | h | h | h | h | h | h | h
  · exact cov 2 2 (by decide +kernel) x y s (by omega)
  · exact cov 1 0 (by decide +kernel) x y s (by omega)
  · exact cov 2 0 (by decide +kernel) x y s (by omega)
  · exact cov 3 0 (by decide +kernel) x y s (by omega)
  · exact cov (-1) 3 (by decide +kernel) x y s (by omega)
  · exact cov 0 3 (by decide +kernel) x y s (by omega)
  · exact cov 0 2 (by decide +kernel) x y s (by omega)
  · exact cov 1 2 (by decide +kernel) x y s (by omega)

end OMA.W504642

theorem OMA.solution : type_of% @OMA.S_mo_504642.main :=
  ⟨OMA.W504642.V, inferInstance, OMA.W504642.N, OMA.W504642.T, OMA.W504642.A,
    fun v => ⟨OMA.W504642.card_N v, OMA.W504642.not_self v⟩,
    OMA.W504642.symm_N, OMA.W504642.conn, ⟨_, _, OMA.W504642.obs⟩,
    OMA.W504642.pres 1 1 false (by decide), OMA.W504642.sup, OMA.W504642.covAll⟩
