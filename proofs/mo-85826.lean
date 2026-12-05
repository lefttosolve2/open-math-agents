import OMAStatements.S_mo_85826

namespace OMA.S_mo_85826

def adjR (n d : ℕ) : Sum (ZMod n) (ZMod n) → Sum (ZMod n) (ZMod n) → Prop
  | .inl a, .inr b => (a + b).val < d
  | .inr b, .inl a => (a + b).val < d
  | _, _ => False

def Gd (n d : ℕ) : SimpleGraph (Sum (ZMod n) (ZMod n)) where
  Adj := adjR n d
  symm := by
    constructor
    intro x y h
    rcases x with a | a <;> rcases y with b | b <;> simp_all [adjR]
  loopless := by
    constructor
    intro x h
    rcases x with a | a <;> simp_all [adjR]

lemma card_lt (n : ℕ) [NeZero n] (d : ℕ) (hd : d ≤ n) :
    {c : ZMod n | c.val < d}.ncard = d := by
  have : {c : ZMod n | c.val < d} = (fun m : ℕ => (m : ZMod n)) '' Set.Iio d := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · intro h; exact ⟨c.val, h, ZMod.natCast_zmod_val c⟩
    · rintro ⟨m, hm, rfl⟩
      rw [ZMod.val_cast_of_lt (by omega)]; exact hm
  rw [this, Set.InjOn.ncard_image, Set.ncard_Iio_nat]
  intro x hx y hy h
  simp only [Set.mem_Iio] at hx hy
  have := congrArg ZMod.val h
  simp only at this
  rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this

lemma card_shift (n : ℕ) [NeZero n] (d : ℕ) (hd : d ≤ n) (a : ZMod n) :
    {b : ZMod n | (a + b).val < d}.ncard = d := by
  have : {b : ZMod n | (a + b).val < d} = (fun c => c - a) '' {c : ZMod n | c.val < d} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h; exact ⟨a + b, h, by ring⟩
    · rintro ⟨c, hc, rfl⟩; simpa using hc
  rw [this, Set.ncard_image_of_injective _ (sub_left_injective), card_lt n d hd]

lemma deg (n : ℕ) [NeZero n] (d : ℕ) (hd : d ≤ n) (v : Sum (ZMod n) (ZMod n)) :
    degreeOf (Gd n d) v = d := by
  unfold degreeOf
  rw [Nat.card_coe_set_eq]
  rcases v with a | a
  · have : (Gd n d).neighborSet (.inl a) = Sum.inr '' {b : ZMod n | (a + b).val < d} := by
      ext y
      rcases y with b | b <;> simp [SimpleGraph.mem_neighborSet, Gd, adjR]
    rw [this, Set.ncard_image_of_injective _ Sum.inr_injective, card_shift n d hd]
  · have : (Gd n d).neighborSet (.inr a) = Sum.inl '' {b : ZMod n | (a + b).val < d} := by
      ext y
      rcases y with b | b <;> simp [SimpleGraph.mem_neighborSet, Gd, adjR, add_comm]
    rw [this, Set.ncard_image_of_injective _ Sum.inl_injective, card_shift n d hd]

end OMA.S_mo_85826

theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by
  intro n _ p
  refine ⟨p.map (fun d => OMA.S_mo_85826.Gd n d.val), fun v => ?_⟩
  rw [PMF.map_comp]
  congr 1
  funext d
  exact OMA.S_mo_85826.deg n d.val (by omega) v
