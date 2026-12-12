import OMAStatements.S_mo_176316
import Mathlib

-- Problem: mo-176316
-- Upstream: https://mathoverflow.net/questions/176316
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_176316
open OMA.S_mo_176316
abbrev P := PG23Point
abbrev V := Fin 3 → ZMod 3

theorem size : Fintype.card P = 13 := by decide +kernel
theorem four : ∀ l : P, (Finset.univ.filter (fun p : P => incident p l)).card = 4 := by decide +kernel
theorem uniq : ∀ a b l k : P, a ≠ b → incident a l → incident b l → incident a k → incident b k → l = k := by decide +kernel

theorem through : ∀ a b : P, a ≠ b →
    incident a (lineThrough a b) ∧ incident b (lineThrough a b) := by decide +kernel

theorem join : ∀ a b : P, a ≠ b →
    incident a (lineThrough a b) ∧ incident b (lineThrough a b) ∧
    ∀ l : P, incident a l → incident b l → l = lineThrough a b := by
  intro a b h
  obtain ⟨ha,hb⟩ := through a b h
  exact ⟨ha,hb,fun l u v => uniq a b l _ h u v ha hb⟩

def plus (a b : P) := if h : a.vec + b.vec ≠ 0 then mkPoint (a.vec + b.vec) h else a
def minus (a b : P) := if h : a.vec - b.vec ≠ 0 then mkPoint (a.vec - b.vec) h else b

theorem data4 : ∀ a b : P, a ≠ b →
    plus a b ≠ a ∧ plus a b ≠ b ∧ minus a b ≠ a ∧ minus a b ≠ b ∧
    plus a b ≠ minus a b ∧ incident (plus a b) (lineThrough a b) ∧
    incident (minus a b) (lineThrough a b) := by decide +kernel

theorem canon : ∀ a : P, a.vec ≠ 0 ∧ normalizeVec a.vec = a.vec := by decide +kernel
theorem normNeg : ∀ v : V, normalizeVec (-v) = normalizeVec v := by decide +kernel
theorem signs : ∀ v : V, v ≠ 0 → normalizeVec v = v ∨ normalizeVec v = -v := by decide +kernel

variable {a b c d l : P}

theorem raw (h : a ≠ b) :
    conwayMove a b = Equiv.swap a b * Equiv.swap (plus a b) (minus a b) := by
  unfold conwayMove
  rw [dif_pos h]
  rfl

theorem cover (h : a ≠ b) (ha : incident a l) (hb : incident b l) :
    ∀ x, incident x l ↔ x = a ∨ x = b ∨ x = plus a b ∨ x = minus a b := by
  obtain ⟨ca,cb,da,db,cd,hc,hd⟩ := data4 a b h
  have el := (join a b h).2.2 l ha hb
  subst l
  let s : Finset P := {a,b,plus a b,minus a b}
  have e : s = Finset.univ.filter (fun x => incident x (lineThrough a b)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> simp [ha,hb,hc,hd]
    · rw [four]
      simp [s, Finset.card_insert_of_notMem, h, ca.symm, cb.symm, da.symm, db.symm, cd]
  intro x
  have t := Finset.ext_iff.mp e x
  simpa [s] using t.symm

theorem swaps (h : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b)
    (cd : c ≠ d) (ha : incident a l) (hb : incident b l) (hc : incident c l)
    (hd : incident d l) : conwayMove a b = Equiv.swap a b * Equiv.swap c d := by
  rw [raw h]
  have u := (cover h ha hb c).mp hc
  have v := (cover h ha hb d).mp hd
  simp only [ca,cb,da,db,false_or] at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    first | contradiction | rfl | rw [Equiv.swap_comm (plus a b)]

theorem basic (h : a ≠ b) :
    conwayMove a b ^ 2 = 1 ∧ conwayMove a b = conwayMove b a ∧
    conwayMove a b a = b ∧ conwayMove a b b = a ∧
    Equiv.Perm.sign (conwayMove a b) = 1 ∧
    (∀ x, incident x (lineThrough a b) → conwayMove a b x ≠ x) ∧
    (∀ x, ¬ incident x (lineThrough a b) → conwayMove a b x = x) := by
  obtain ⟨ca,cb,da,db,cd,hc,hd⟩ := data4 a b h
  obtain ⟨ha,hb⟩ := through a b h
  rw [swaps h.symm cb ca db da cd hb ha hc hd, Equiv.swap_comm b a, raw h]
  refine ⟨?_,rfl,?_,?_,?_,?_,?_⟩
  · apply Equiv.Perm.ext
    intro x
    by_cases hx : incident x (lineThrough a b)
    · rcases (cover h ha hb x).mp hx with rfl|rfl|rfl|rfl <;>
        simp [pow_two, Equiv.swap_apply_def, ca, cb, da, db, ca.symm, cb.symm,
          da.symm, db.symm]
    · rw [cover h ha hb] at hx
      simp only [not_or] at hx
      simp [pow_two, Equiv.swap_apply_def, hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  · simp [Equiv.swap_apply_def, ca.symm, da.symm]
  · simp [Equiv.swap_apply_def, cb.symm, db.symm]
  · rw [map_mul, Equiv.Perm.sign_swap h, Equiv.Perm.sign_swap cd, neg_mul_neg, one_mul]
  · intro x hx
    rcases (cover h ha hb x).mp hx with rfl|rfl|rfl|rfl <;>
      simp [Equiv.swap_apply_def, h, h.symm, ca, cb, da, db, ca.symm, cb.symm,
        da.symm, db.symm, cd, cd.symm]
  · intro x hx
    rw [cover h ha hb] at hx
    simp only [not_or] at hx
    simp [Equiv.swap_apply_def, hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]

theorem klein (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : incident a l) (hb : incident b l) (hc : incident c l) :
    conwayMove b c * conwayMove a b = conwayMove a c := by
  obtain ⟨ca,cb,da,db,cd,hp,hm⟩ := data4 a b ab
  have el := (join a b ab).2.2 l ha hb
  subst l
  obtain ⟨d,ad,bd,dc,hd⟩ : ∃ d, a ≠ d ∧ b ≠ d ∧ d ≠ c ∧ incident d (lineThrough a b) := by
    rcases (cover ab ha hb c).mp hc with h|h|rfl|rfl
    · exact (ac h.symm).elim
    · exact (bc h.symm).elim
    · exact ⟨_, da.symm, db.symm, cd.symm, hm⟩
    · exact ⟨_, ca.symm, cb.symm, cd, hp⟩
  rw [swaps bc ab ac bd.symm dc ad hb hc ha hd,
      swaps ab ac.symm bc.symm ad.symm bd.symm dc.symm ha hb hc hd,
      swaps ac ab.symm bc ad.symm dc bd ha hc hb hd]
  apply Equiv.Perm.ext
  intro x
  by_cases hx : x = a ∨ x = b ∨ x = c ∨ x = d
  · rcases hx with rfl|rfl|rfl|rfl <;>
      simp [Equiv.swap_apply_def, ab, ac, ad, bc, bd, dc, ab.symm, ac.symm,
        ad.symm, bc.symm, bd.symm, dc.symm]
  simp only [not_or] at hx
  simp [Equiv.swap_apply_def, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

theorem step (a b : P) : conwayMove a b a = b ∧ Equiv.Perm.sign (conwayMove a b) = 1 := by
  by_cases h : a = b
  · subst b
    simp [conwayMove]
  exact ⟨(basic h).2.2.1, (basic h).2.2.2.2.1⟩

theorem walk (w : List P) (a z : P) (hw : w ≠ []) (hz : w.getLast? = some z) :
    walkPerm a w a = z ∧ Equiv.Perm.sign (walkPerm a w) = 1 := by
  induction w generalizing a with
  | nil => contradiction
  | cons b w ih =>
    rw [walkPerm, Equiv.Perm.mul_apply, (step a b).1, map_mul, (step a b).2, mul_one]
    cases w with
    | nil =>
      simp at hz
      simp [walkPerm,hz]
    | cons c t => exact ih b (by simp) (by simpa using hz)

abbrev Mat := Matrix (Fin 3) (Fin 3) (ZMod 3)
variable {M : Mat}

theorem rep (h : IsUnit M.det) (p : P) :
    (projActFun M p).vec = M.mulVec p.vec ∨ (projActFun M p).vec = -M.mulVec p.vec := by
  have inj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr h)
  have hn : M.mulVec p.vec ≠ 0 := fun e => (canon p).1 (inj (by simpa using e))
  unfold projActFun
  rw [dif_pos hn]
  exact signs _ hn

theorem inject (h : IsUnit M.det) : Function.Injective (projActFun M) := by
  intro p q eq
  have inj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr h)
  have u := rep h p
  rw [eq] at u
  have v : p.vec = q.vec ∨ p.vec = -q.vec := by
    rcases u with u|u <;> rcases rep h q with t|t
    · exact Or.inl (inj (u.symm.trans t))
    · exact Or.inr (inj (by rw [Matrix.mulVec_neg, ← u, t]))
    · exact Or.inr (inj (by rw [Matrix.mulVec_neg, ← t, u, neg_neg]))
    · exact Or.inl (inj (neg_injective (u.symm.trans t)))
  have e : p.vec = q.vec := by
    rw [← (canon p).2]
    rcases v with v|v
    · rw [v, (canon q).2]
    · rw [v, normNeg, (canon q).2]
  cases p
  cases q
  congr

theorem dual (h : IsUnit M.det) (p l : P) :
    incident (projActFun M p) l ↔ incident p (projActFun M.transpose l) := by
  have ht : IsUnit M.transpose.det := by rwa [Matrix.det_transpose]
  change (projActFun M p).vec ⬝ᵥ l.vec = 0 ↔ p.vec ⬝ᵥ (projActFun M.transpose l).vec = 0
  rcases rep h p with u|u <;> rcases rep ht l with v|v <;>
    simp [u,v, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem equivariance (h : IsUnit M.det) (a b x : P) :
    projActFun M (conwayMove a b x) =
      conwayMove (projActFun M a) (projActFun M b) (projActFun M x) := by
  by_cases ab : a = b
  · subst b
    simp [conwayMove]
  have f := inject h
  obtain ⟨ca,cb,da,db,cd,hc,hd⟩ := data4 a b ab
  obtain ⟨u,v⟩ := through _ _ (f.ne ab)
  have e := (join a b ab).2.2 _ ((dual h _ _).mp u) ((dual h _ _).mp v)
  have C := (dual h (plus a b) _).mpr (e.symm ▸ hc : incident (plus a b)
    (projActFun M.transpose (lineThrough (projActFun M a) (projActFun M b))))
  have D := (dual h (minus a b) _).mpr (e.symm ▸ hd : incident (minus a b)
    (projActFun M.transpose (lineThrough (projActFun M a) (projActFun M b))))
  rw [swaps (f.ne ab) (f.ne ca) (f.ne cb) (f.ne da) (f.ne db) (f.ne cd) u v C D, raw ab]
  simp only [Equiv.Perm.mul_apply, f.map_swap]

theorem sym (p l : P) : incident p l ↔ incident l p := by
  simp [incident, mul_comm]

end OMA.Aux_mo_176316

open OMA.S_mo_176316 OMA.Aux_mo_176316

theorem OMA.solution : type_of% @OMA.S_mo_176316.main := by
  refine ⟨size, four, ?_, OMA.Aux_mo_176316.join, ?_, fun _ _ h => basic h,
    fun _ _ _ _ ab ac bc ha hb hc => klein ab ac bc ha hb hc,
    fun a w hw hz => walk w a a hw hz, ?_⟩
  · intro p
    have e : Finset.univ.filter (fun l => incident p l) =
        Finset.univ.filter (fun l => incident l p) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact sym p l
    rw [e]
    exact four p
  · intro a b h
    obtain ⟨ha,hb,u⟩ := OMA.Aux_mo_176316.join a b h
    exact ⟨_, ⟨(sym _ _).mp ha, (sym _ _).mp hb⟩,
      fun x hx => u x ((sym _ _).mp hx.1) ((sym _ _).mp hx.2)⟩
  · intro M h
    exact ⟨Finite.injective_iff_bijective.mp (inject h), equivariance h⟩
