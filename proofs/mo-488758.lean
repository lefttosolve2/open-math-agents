import OMAStatements.S_mo_488758

namespace OMA.S_mo_488758

private abbrev T := FreeMagma Unit
private def leaf : T := .of ()

private theorem eval_node {A : Type} [Mul A] (x : A) (a b : T) :
    eval x (a * b) = eval x a * eval x b :=
  (FreeMagma.lift (fun _ : Unit => x)).map_mul a b

private def height : T → ℕ
  | .of _ => 0
  | .mul a b => max (height a) (height b) + 1

private noncomputable def bounded : ℕ → Finset T
  | 0 => {leaf}
  | n+1 => by
      classical
      exact insert leaf (((bounded n) ×ˢ (bounded n)).image (fun p => FreeMagma.mul p.1 p.2))

private theorem mem_bounded (n : ℕ) (t : T) (h : height t ≤ n) : t ∈ bounded n := by
  classical
  induction n generalizing t with
  | zero =>
    cases t with
    | of u => cases u; simp [bounded, leaf]
    | mul a b => simp [height] at h
  | succ n ih =>
    cases t with
    | of u => cases u; simp [bounded, leaf]
    | mul a b =>
      have h' : max (height a) (height b) ≤ n := by simpa [height] using h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_product.mpr ⟨ih a ((le_max_left _ _).trans h'),
          ih b ((le_max_right _ _).trans h')⟩, rfl⟩)

private def leaves : T → ℕ
  | .of _ => 1
  | .mul a b => leaves a + leaves b

private theorem leaves_pos (t : T) : 0 < leaves t := by
  induction t with
  | of u => simp [leaves]
  | mul a b ha hb => simp only [leaves]; omega

private inductive Ctx
  | hole
  | left (c : Ctx) (b : T)
  | right (a : T) (c : Ctx)

private def Ctx.plug : Ctx → T → T
  | .hole, t => t
  | .left c b, t => .mul (c.plug t) b
  | .right a c, t => .mul a (c.plug t)

private def Ctx.cost : Ctx → ℕ
  | .hole => 0
  | .left c b => c.cost + leaves b
  | .right a c => leaves a + c.cost

private theorem leaves_plug (c : Ctx) (t : T) : leaves (c.plug t) = leaves t + c.cost := by
  induction c with
  | hole => simp [Ctx.plug, Ctx.cost]
  | left c b ih => simp only [Ctx.plug, Ctx.cost, leaves, ih, Nat.add_assoc]
  | right a c ih => simp only [Ctx.plug, Ctx.cost, leaves, ih]; omega

private theorem eval_plug {A : Type} [Mul A] (x : A) (c : Ctx) {s t : T}
    (h : eval x s = eval x t) : eval x (c.plug s) = eval x (c.plug t) := by
  induction c with
  | hole => exact h
  | left c b ih => simp [Ctx.plug, eval_node, ih]
  | right a c ih => simp [Ctx.plug, eval_node, ih]

private def Below (a b : T) : Prop := ∃ c : Ctx, c.plug b = a ∧ 0 < c.cost

private theorem long_spine (t : T) : ∃ l : List T, l.length = height t + 1 ∧
    (∀ b ∈ l, ∃ c : Ctx, c.plug b = t) ∧ l.Pairwise Below := by
  induction t with
  | of u =>
    refine ⟨[.of u], rfl, ?_, by simp⟩
    intro b hb
    rw [List.mem_singleton] at hb
    exact ⟨.hole, hb⟩
  | mul a b ha hb =>
    by_cases h : height a ≤ height b
    · obtain ⟨l, hl, hmem, hp⟩ := hb
      refine ⟨FreeMagma.mul a b :: l, ?_, ?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
      · simp [height, max_eq_right h, hl]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨.hole, rfl⟩
        · obtain ⟨c, hc⟩ := hmem u hu
          exact ⟨.right a c, by simp [Ctx.plug, hc]⟩
      · intro u hu
        obtain ⟨c, hc⟩ := hmem u hu
        exact ⟨.right a c, by simp [Ctx.plug, hc], by
          have := leaves_pos a
          simp only [Ctx.cost]; omega⟩
    · obtain ⟨l, hl, hmem, hp⟩ := ha
      refine ⟨FreeMagma.mul a b :: l, ?_, ?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
      · simp [height, max_eq_left (le_of_lt (lt_of_not_ge h)), hl]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨.hole, rfl⟩
        · obtain ⟨c, hc⟩ := hmem u hu
          exact ⟨.left c b, by simp [Ctx.plug, hc]⟩
      · intro u hu
        obtain ⟨c, hc⟩ := hmem u hu
        exact ⟨.left c b, by simp [Ctx.plug, hc], by
          have := leaves_pos b
          simp only [Ctx.cost]; omega⟩

private theorem eval_count (k : ℕ) (t : T) :
    eval (Multiplicative.ofAdd (1 : ZMod k)) t = Multiplicative.ofAdd (leaves t : ZMod k) := by
  induction t with
  | of u => cases u; simp [leaves, eval, FreeMagma.lift_of]
  | mul a b ha hb =>
    change eval (Multiplicative.ofAdd (1 : ZMod k)) (a * b) = _
    rw [eval_node, ha, hb]
    change Multiplicative.ofAdd ((leaves a : ZMod k) + (leaves b : ZMod k)) =
      Multiplicative.ofAdd ((leaves a + leaves b : ℕ) : ZMod k)
    rw [Nat.cast_add]

private theorem pump {A : Type} [Mul A] (x m : A) (a b : T) (outer inner : Ctx)
    (ho : eval x (outer.plug a) = m) (hi : inner.plug b = a)
    (he : eval x a = eval x b) (hd : 0 < inner.cost) :
    ∃ (N : Type) (_ : Finite N) (_ : Mul N) (y n₁ n₂ : N), n₁ ≠ n₂ ∧
      {t : T | eval x t = m ∧ eval y t = n₁}.Infinite ∧
      {t : T | eval x t = m ∧ eval y t = n₂}.Infinite := by
  let d := inner.cost
  let k := d + 1
  let : NeZero k := ⟨by dsimp [k]; omega⟩
  let N := Multiplicative (ZMod k)
  let y : N := Multiplicative.ofAdd 1
  let base := leaves b + outer.cost
  let f (i : ℕ) := outer.plug ((inner.plug)^[i] b)
  have hf (i : ℕ) : eval x (f i) = m := by
    have hh (j : ℕ) : eval x ((inner.plug)^[j] b) = eval x b := by
      induction j with
      | zero => rfl
      | succ j hj => rw [Function.iterate_succ_apply', eval_plug x inner hj, hi, he]
    exact (eval_plug x outer ((hh i).trans he.symm)).trans ho
  have hs (i : ℕ) : leaves (f i) = base + i * d := by
    have hh (j : ℕ) : leaves ((inner.plug)^[j] b) = leaves b + j * d := by
      induction j with
      | zero => simp
      | succ j hj =>
        rw [Function.iterate_succ_apply', leaves_plug, hj, Nat.succ_mul]
        simp [d, Nat.add_assoc]
    dsimp [f]
    rw [leaves_plug, hh]
    dsimp [base]
    omega
  have hdk : (d : ZMod k) ≠ 0 := by
    intro hz
    have hh := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d k).mp hz)
    dsimp [k] at hh
    omega
  have hclass (j : ℕ) :
      {t : T | eval x t = m ∧ eval y t = Multiplicative.ofAdd ((base + j*d : ℕ) : ZMod k)}.Infinite := by
    let g (i : ℕ) := f (k*i+j)
    have hg : Function.Injective g := by
      intro i i' e
      have e' := congrArg leaves e
      change leaves (f (k*i+j)) = leaves (f (k*i'+j)) at e'
      rw [hs, hs] at e'
      have ep := Nat.add_left_cancel e'
      have eq := Nat.eq_of_mul_eq_mul_right hd ep
      exact Nat.eq_of_mul_eq_mul_left (by dsimp [k]; omega) (Nat.add_right_cancel eq)
    apply (Set.infinite_range_of_injective hg).mono
    rintro t ⟨i, rfl⟩
    refine ⟨hf _, ?_⟩
    change eval (Multiplicative.ofAdd (1 : ZMod k)) (f (k*i+j)) = _
    rw [eval_count, hs]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add]
  refine ⟨N, inferInstance, inferInstance, y, Multiplicative.ofAdd ((base + 0*d : ℕ) : ZMod k),
    Multiplicative.ofAdd ((base + 1*d : ℕ) : ZMod k), ?_, hclass 0, hclass 1⟩
  intro e
  have e' := congrArg Multiplicative.toAdd e
  change ((base + 0*d : ℕ) : ZMod k) = ((base + 1*d : ℕ) : ZMod k) at e'
  simp only [zero_mul, one_mul, Nat.add_zero, Nat.cast_add] at e'
  exact hdk (add_left_cancel (by simpa using e'.symm : (base : ZMod k) + (d : ZMod k) = (base : ZMod k) + 0))

end OMA.S_mo_488758

open OMA.S_mo_488758 in
theorem OMA.solution : type_of% @OMA.S_mo_488758.main := by
  classical
  intro M _ _ x m hinf
  letI := Fintype.ofFinite M
  obtain ⟨t, ht, hlarge⟩ := hinf.exists_notMem_finset (bounded (Fintype.card M))
  have hheight : Fintype.card M < height t := lt_of_not_ge (fun h => hlarge (mem_bounded _ _ h))
  obtain ⟨l, hl, hm, hp⟩ := long_spine t
  have hrepeat : ∃ a ∈ l, ∃ b ∈ l, Below a b ∧ eval x a = eval x b := by
    by_contra hn
    have hnd : (l.map (eval x)).Nodup := List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      (hp.imp_of_mem (fun ha hb hab he => hn ⟨_, ha, _, hb, hab, he⟩)))
    have hh := hnd.length_le_card
    rw [List.length_map, hl] at hh
    omega
  obtain ⟨a, ha, b, _, ⟨inner, hi, hd⟩, he⟩ := hrepeat
  obtain ⟨outer, ho⟩ := hm a ha
  exact pump x m a b outer inner (ho ▸ ht) hi he hd
