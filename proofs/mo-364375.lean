import OMAStatements.S_mo_364375

namespace OMA.S_mo_364375

section GroupAndVectorAlgebra

private theorem mul_one (D : BruhatTitsData) (a : D.N) : D.mul a D.one = a := by
  have h1 : D.mul (D.inv a) (D.mul a D.one) = D.mul (D.inv a) a := by
    rw [← D.mul_assoc, D.inv_mul, D.one_mul]
  have h2 := congrArg (D.mul (D.inv (D.inv a))) h1
  rw [← D.mul_assoc, D.inv_mul, D.one_mul, ← D.mul_assoc, D.inv_mul, D.one_mul] at h2
  exact h2

private theorem mul_inv (D : BruhatTitsData) (a : D.N) : D.mul a (D.inv a) = D.one := by
  have h1 : D.mul (D.inv a) (D.mul a (D.inv a)) = D.mul (D.inv a) D.one := by
    rw [← D.mul_assoc, D.inv_mul, D.one_mul, mul_one]
  have h2 := congrArg (D.mul (D.inv (D.inv a))) h1
  rw [← D.mul_assoc, D.inv_mul, D.one_mul, ← D.mul_assoc, D.inv_mul, D.one_mul] at h2
  exact h2

private theorem wmul_one (D : BruhatTitsData) (a : D.W) : D.wmul a D.wone = a := by
  have h1 : D.wmul (D.winv a) (D.wmul a D.wone) = D.wmul (D.winv a) a := by
    rw [← D.wmul_assoc, D.winv_mul, D.wone_mul]
  have h2 := congrArg (D.wmul (D.winv (D.winv a))) h1
  rw [← D.wmul_assoc, D.winv_mul, D.wone_mul, ← D.wmul_assoc, D.winv_mul, D.wone_mul] at h2
  exact h2

private theorem wmul_inv (D : BruhatTitsData) (a : D.W) : D.wmul a (D.winv a) = D.wone := by
  have h1 : D.wmul (D.winv a) (D.wmul a (D.winv a)) = D.wmul (D.winv a) D.wone := by
    rw [← D.wmul_assoc, D.winv_mul, D.wone_mul, wmul_one]
  have h2 := congrArg (D.wmul (D.winv (D.winv a))) h1
  rw [← D.wmul_assoc, D.winv_mul, D.wone_mul, ← D.wmul_assoc, D.winv_mul, D.wone_mul] at h2
  exact h2

private theorem wmul_left_cancel (D : BruhatTitsData) {a b c : D.W}
    (h : D.wmul a b = D.wmul a c) : b = c := by
  have h1 := congrArg (D.wmul (D.winv a)) h
  rw [← D.wmul_assoc, ← D.wmul_assoc, D.winv_mul, D.wone_mul, D.wone_mul] at h1
  exact h1

private theorem proj_one (D : BruhatTitsData) : D.proj D.one = D.wone := by
  have h : D.wmul (D.proj D.one) (D.proj D.one) = D.wmul (D.proj D.one) D.wone := by
    rw [← D.proj_mul, D.one_mul, wmul_one]
  exact wmul_left_cancel D h

private theorem proj_inv (D : BruhatTitsData) (a : D.N) :
    D.proj (D.inv a) = D.winv (D.proj a) := by
  have h : D.wmul (D.proj a) (D.proj (D.inv a)) = D.wmul (D.proj a) (D.winv (D.proj a)) := by
    rw [← D.proj_mul, mul_inv, proj_one, wmul_inv]
  exact wmul_left_cancel D h

private theorem vadd_zero (D : BruhatTitsData) (v : D.V) : D.vadd v D.vzero = v := by
  rw [D.vadd_comm, D.vzero_add]

private theorem vneg_add (D : BruhatTitsData) (v : D.V) : D.vadd (D.vneg v) v = D.vzero := by
  rw [D.vadd_comm, D.vadd_neg]

private theorem vadd_left_cancel (D : BruhatTitsData) {u v w : D.V}
    (h : D.vadd u v = D.vadd u w) : v = w := by
  have h1 := congrArg (D.vadd (D.vneg u)) h
  rw [← D.vadd_assoc, ← D.vadd_assoc, vneg_add, D.vzero_add, D.vzero_add] at h1
  exact h1

private theorem vneg_eq_of_vadd_eq_zero (D : BruhatTitsData) {u v : D.V}
    (h : D.vadd u v = D.vzero) : v = D.vneg u := by
  apply vadd_left_cancel D (u := u)
  rw [h, D.vadd_neg]

private theorem vneg_zero (D : BruhatTitsData) : D.vneg D.vzero = D.vzero := by
  symm
  apply vneg_eq_of_vadd_eq_zero D
  exact D.vzero_add D.vzero

private theorem vneg_vadd (D : BruhatTitsData) (u v : D.V) :
    D.vneg (D.vadd u v) = D.vadd (D.vneg u) (D.vneg v) := by
  symm
  apply vneg_eq_of_vadd_eq_zero D
  rw [D.vadd_assoc, ← D.vadd_assoc v (D.vneg u) (D.vneg v), D.vadd_comm v (D.vneg u),
    D.vadd_assoc (D.vneg u) v (D.vneg v), D.vadd_neg, vadd_zero, D.vadd_neg]

private theorem eq_of_vadd_vneg_eq_zero (D : BruhatTitsData) {u v : D.V}
    (h : D.vadd u (D.vneg v) = D.vzero) : u = v := by
  have h1 := congrArg (fun x => D.vadd x v) h
  rw [D.vadd_assoc, vneg_add, vadd_zero, D.vzero_add] at h1
  exact h1

private theorem wAct_zero (D : BruhatTitsData) (w : D.W) : D.wAct w D.vzero = D.vzero := by
  have h : D.vadd (D.wAct w D.vzero) (D.wAct w D.vzero) = D.vadd (D.wAct w D.vzero) D.vzero := by
    rw [← D.wAct_add, D.vzero_add, vadd_zero]
  exact vadd_left_cancel D h

private theorem wAct_neg (D : BruhatTitsData) (w : D.W) (v : D.V) :
    D.wAct w (D.vneg v) = D.vneg (D.wAct w v) := by
  apply vneg_eq_of_vadd_eq_zero D
  rw [← D.wAct_add, D.vadd_neg, wAct_zero]

private theorem nu_congr (D : BruhatTitsData) {a b : D.N} (hab : a = b)
    (ha : D.proj a = D.wone) (hb : D.proj b = D.wone) : D.nu a ha = D.nu b hb := by
  cases hab
  rfl

private theorem list_map_congr {α β : Type} (l : List α) (f g : α → β)
    (h : ∀ x, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.map, h a, ih]

private theorem nu_one (D : BruhatTitsData) : D.nu D.one (proj_one D) = D.vzero := by
  have h : D.vadd (D.nu D.one (proj_one D)) (D.nu D.one (proj_one D)) =
      D.vadd (D.nu D.one (proj_one D)) D.vzero := by
    rw [← D.nu_mul D.one D.one (proj_one D) (proj_one D) (by rw [D.one_mul]; exact proj_one D),
      vadd_zero]
    congr 1
    exact D.one_mul D.one
  exact vadd_left_cancel D h

private theorem natVSMul_add (D : BruhatTitsData) (m : Nat) (u v : D.V) :
    natVSMul D.vadd D.vzero m (D.vadd u v) =
      D.vadd (natVSMul D.vadd D.vzero m u) (natVSMul D.vadd D.vzero m v) := by
  induction m with
  | zero => simp [natVSMul, D.vzero_add]
  | succ k ih =>
    simp only [natVSMul, ih]
    rw [D.vadd_assoc, ← D.vadd_assoc (natVSMul D.vadd D.vzero k v) u v,
      D.vadd_comm (natVSMul D.vadd D.vzero k v) u, D.vadd_assoc u, ← D.vadd_assoc]

private theorem natVSMul_neg (D : BruhatTitsData) (m : Nat) (v : D.V) :
    natVSMul D.vadd D.vzero m (D.vneg v) = D.vneg (natVSMul D.vadd D.vzero m v) := by
  induction m with
  | zero => simp [natVSMul, vneg_zero]
  | succ k ih => simp [natVSMul, ih, vneg_vadd]

private theorem wAct_natVSMul (D : BruhatTitsData) (w : D.W) (m : Nat) (v : D.V) :
    D.wAct w (natVSMul D.vadd D.vzero m v) = natVSMul D.vadd D.vzero m (D.wAct w v) := by
  induction m with
  | zero => exact wAct_zero D w
  | succ k ih => simp [natVSMul, D.wAct_add, ih]

private theorem natVSMul_cancel (D : BruhatTitsData) {m : Nat} (hm : m > 0) {u v : D.V}
    (h : natVSMul D.vadd D.vzero m u = natVSMul D.vadd D.vzero m v) : u = v := by
  apply eq_of_vadd_vneg_eq_zero D
  apply D.vadd_torsion_free m hm
  rw [natVSMul_add, natVSMul_neg, h, D.vadd_neg]

private theorem vdiv_add (D : BruhatTitsData) (m : Nat) (hm : m > 0) (u v : D.V) :
    D.vdiv m hm (D.vadd u v) = D.vadd (D.vdiv m hm u) (D.vdiv m hm v) := by
  apply natVSMul_cancel D hm
  rw [D.vdiv_mul, natVSMul_add, D.vdiv_mul, D.vdiv_mul]

private theorem vdiv_wAct (D : BruhatTitsData) (w : D.W) (m : Nat) (hm : m > 0) (v : D.V) :
    D.wAct w (D.vdiv m hm v) = D.vdiv m hm (D.wAct w v) := by
  apply natVSMul_cancel D hm
  rw [← wAct_natVSMul, D.vdiv_mul, D.vdiv_mul]

private theorem vdiv_natVSMul (D : BruhatTitsData) (m : Nat) (hm : m > 0) (v : D.V) :
    D.vdiv m hm (natVSMul D.vadd D.vzero m v) = v := by
  apply natVSMul_cancel D hm
  rw [D.vdiv_mul]

end GroupAndVectorAlgebra

section FiniteSumAndChoice

private def listSum (D : BruhatTitsData) : List D.V → D.V
  | [] => D.vzero
  | v :: vs => D.vadd v (listSum D vs)

private theorem listSum_map_const (D : BruhatTitsData) {α : Type} (l : List α) (v : D.V) :
    listSum D (l.map (fun _ => v)) = natVSMul D.vadd D.vzero l.length v := by
  induction l with
  | nil => rfl
  | cons _ tl ih =>
    simp only [List.map, listSum, List.length, natVSMul, ih]
    rw [D.vadd_comm]

private theorem listSum_map_add (D : BruhatTitsData) {α : Type} (l : List α) (f g : α → D.V) :
    listSum D (l.map (fun x => D.vadd (f x) (g x))) =
      D.vadd (listSum D (l.map f)) (listSum D (l.map g)) := by
  induction l with
  | nil => simp [listSum, D.vzero_add]
  | cons a tl ih =>
    simp only [List.map, listSum, ih]
    rw [D.vadd_assoc, ← D.vadd_assoc (g a) (listSum D (tl.map f)),
      D.vadd_comm (g a) (listSum D (tl.map f)), D.vadd_assoc (listSum D (tl.map f)),
      ← D.vadd_assoc]

private theorem wAct_listSum (D : BruhatTitsData) {α : Type} (w : D.W) (l : List α) (f : α → D.V) :
    D.wAct w (listSum D (l.map f)) = listSum D (l.map (fun x => D.wAct w (f x))) := by
  induction l with
  | nil => exact wAct_zero D w
  | cons a tl ih => simp only [List.map, listSum, D.wAct_add, ih]

private def listErase {α : Type} (dec : DecidableEq α) (a : α) : List α → List α
  | [] => []
  | x :: xs =>
    match dec x a with
    | isTrue _ => xs
    | isFalse _ => x :: listErase dec a xs

private theorem mem_listErase_of_ne {α : Type} (dec : DecidableEq α) {a x : α}
    (l : List α) (hx : x ∈ l) (hne : x ≠ a) : x ∈ listErase dec a l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listErase]
    cases h : dec y a with
    | isTrue heq =>
      cases hx with
      | head => exact absurd heq hne
      | tail _ hmem => exact hmem
    | isFalse _ =>
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

private theorem mem_of_mem_listErase {α : Type} (dec : DecidableEq α) {a x : α}
    (l : List α) (hx : x ∈ listErase dec a l) : x ∈ l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listErase] at hx
    cases h : dec y a with
    | isTrue _ =>
      rw [h] at hx
      exact List.Mem.tail _ hx
    | isFalse _ =>
      rw [h] at hx
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

private theorem not_mem_listErase_of_nodup {α : Type} (dec : DecidableEq α) {a : α}
    (l : List α) (hnd : ListNoDup l) : a ∉ listErase dec a l := by
  induction l with
  | nil => intro h; cases h
  | cons y ys ih =>
    rcases hnd with ⟨hy, hys⟩
    simp only [listErase]
    cases h : dec y a with
    | isTrue heq =>
      subst heq
      exact hy
    | isFalse hne =>
      intro hmem
      cases hmem with
      | head => exact hne rfl
      | tail _ hmem' => exact ih hys hmem'

private theorem listNoDup_listErase {α : Type} (dec : DecidableEq α) (a : α)
    (l : List α) (hnd : ListNoDup l) : ListNoDup (listErase dec a l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    rcases hnd with ⟨hy, hys⟩
    simp only [listErase]
    cases dec y a with
    | isTrue _ => exact hys
    | isFalse _ =>
      exact ⟨fun hmem => hy (mem_of_mem_listErase dec ys hmem), ih hys⟩

private theorem listSum_map_erase (D : BruhatTitsData) {α : Type} (dec : DecidableEq α)
    (a : α) (l : List α) (ha : a ∈ l) (f : α → D.V) :
    listSum D (l.map f) = D.vadd (f a) (listSum D ((listErase dec a l).map f)) := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    simp only [listErase]
    cases h : dec y a with
    | isTrue heq =>
      subst heq
      rfl
    | isFalse hne =>
      have hay : a ∈ ys := by
        cases ha with
        | head => exact absurd rfl hne
        | tail _ hmem => exact hmem
      simp only [List.map, listSum]
      rw [ih hay, ← D.vadd_assoc, D.vadd_comm (f y) (f a), D.vadd_assoc]

private theorem listSum_map_eq_of_nodup (D : BruhatTitsData) {α : Type} (dec : DecidableEq α)
    (l1 l2 : List α) (h1 : ListNoDup l1) (h2 : ListNoDup l2)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → D.V) :
    listSum D (l1.map f) = listSum D (l2.map f) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have hb : b ∈ ([] : List α) := (heq b).mpr (List.Mem.head _)
      cases hb
  | cons a tl ih =>
    rcases h1 with ⟨ha_tl, htl⟩
    have ha2 : a ∈ l2 := (heq a).mp (List.Mem.head _)
    rw [listSum_map_erase D dec a l2 ha2 f]
    simp only [List.map, listSum]
    congr 1
    apply ih (listErase dec a l2) htl (listNoDup_listErase dec a l2 h2)
    intro x
    constructor
    · intro hxtl
      have hne : x ≠ a := fun hxa => ha_tl (hxa ▸ hxtl)
      have hx2 : x ∈ l2 := (heq x).mp (List.Mem.tail _ hxtl)
      exact mem_listErase_of_ne dec l2 hx2 hne
    · intro hxe
      have hne : x ≠ a := fun hxa => not_mem_listErase_of_nodup dec l2 h2 (hxa ▸ hxe)
      have hx1 : x ∈ a :: tl := (heq x).mpr (mem_of_mem_listErase dec l2 hxe)
      cases hx1 with
      | head => exact absurd rfl hne
      | tail _ hmem => exact hmem

private theorem listNoDup_map_inj {α β : Type} (g : α → β) (hinj : ∀ x y, g x = g y → x = y)
    (l : List α) (hnd : ListNoDup l) : ListNoDup (l.map g) := by
  induction l with
  | nil => trivial
  | cons a tl ih =>
    rcases hnd with ⟨ha, htl⟩
    refine ⟨?_, ih htl⟩
    intro hmem
    have : ∃ x ∈ tl, g x = g a := List.mem_map.mp hmem
    rcases this with ⟨x, hxtl, hgx⟩
    exact ha (hinj x a hgx ▸ hxtl)

private theorem listSum_wElems_shift (D : BruhatTitsData) (w2 : D.W) (f : D.W → D.V) :
    listSum D (D.wElems.map (fun y => f (D.wmul w2 y))) = listSum D (D.wElems.map f) := by
  have hmap : D.wElems.map (fun y => f (D.wmul w2 y)) = (D.wElems.map (D.wmul w2)).map f := by
    rw [List.map_map]
    rfl
  rw [hmap]
  apply listSum_map_eq_of_nodup D D.wDecEq (D.wElems.map (D.wmul w2)) D.wElems
  · exact listNoDup_map_inj (D.wmul w2) (fun _ _ h => wmul_left_cancel D h) D.wElems D.wElems_nodup
  · exact D.wElems_nodup
  · intro x
    constructor
    · intro _
      exact D.wElems_complete x
    · intro _
      refine List.mem_map.mpr ⟨D.wmul (D.winv w2) x, D.wElems_complete _, ?_⟩
      rw [← D.wmul_assoc, wmul_inv, D.wone_mul]

private theorem wElems_length_pos (D : BruhatTitsData) : D.wElems.length > 0 := by
  cases h : D.wElems with
  | nil =>
    have hw : D.wone ∈ D.wElems := D.wElems_complete D.wone
    rw [h] at hw
    cases hw
  | cons _ _ => exact Nat.succ_pos _

private theorem exists_section_on_list (D : BruhatTitsData) (l : List D.W) :
    ∃ s : D.W → D.N, ∀ w ∈ l, D.proj (s w) = w := by
  induction l with
  | nil =>
    exact ⟨fun _ => D.one, fun _ h => nomatch h⟩
  | cons a tl ih =>
    rcases ih with ⟨s_tl, hs_tl⟩
    rcases D.proj_surj a with ⟨na, hna⟩
    refine ⟨fun w => match D.wDecEq w a with | isTrue _ => na | isFalse _ => s_tl w, ?_⟩
    intro w hw
    dsimp only
    cases h : D.wDecEq w a with
    | isTrue heq =>
      dsimp only
      rw [heq]
      exact hna
    | isFalse hne =>
      cases hw with
      | head => exact absurd rfl hne
      | tail _ hmem => exact hs_tl w hmem

private theorem exists_section (D : BruhatTitsData) :
    ∃ s : D.W → D.N, ∀ w : D.W, D.proj (s w) = w := by
  rcases exists_section_on_list D D.wElems with ⟨s, hs⟩
  exact ⟨s, fun w => hs w (D.wElems_complete w)⟩

end FiniteSumAndChoice

section BruhatTitsConstruction

private theorem proj_torus_part (D : BruhatTitsData) (s : D.W → D.N)
    (hs : ∀ w, D.proj (s w) = w) (n : D.N) :
    D.proj (D.mul n (D.inv (s (D.proj n)))) = D.wone := by
  rw [D.proj_mul, proj_inv, hs, wmul_inv]

private theorem proj_cocycle (D : BruhatTitsData) (s : D.W → D.N)
    (hs : ∀ w, D.proj (s w) = w) (w1 w2 : D.W) :
    D.proj (D.mul (D.mul (s w1) (s w2)) (D.inv (s (D.wmul w1 w2)))) = D.wone := by
  rw [D.proj_mul, D.proj_mul, proj_inv, hs, hs, hs, wmul_inv]

private def cocycleVal (D : BruhatTitsData) (s : D.W → D.N)
    (hs : ∀ w, D.proj (s w) = w) (w1 w2 : D.W) : D.V :=
  D.nu (D.mul (D.mul (s w1) (s w2)) (D.inv (s (D.wmul w1 w2)))) (proj_cocycle D s hs w1 w2)

private theorem cocycle_identity (D : BruhatTitsData) (s : D.W → D.N)
    (hs : ∀ w, D.proj (s w) = w) (w1 w2 y : D.W) :
    D.vadd (cocycleVal D s hs w1 w2) (cocycleVal D s hs (D.wmul w1 w2) y) =
      D.vadd (D.wAct w1 (cocycleVal D s hs w2 y)) (cocycleVal D s hs w1 (D.wmul w2 y)) := by
  let e12 := D.mul (D.mul (s w1) (s w2)) (D.inv (s (D.wmul w1 w2)))
  let e12y := D.mul (D.mul (s (D.wmul w1 w2)) (s y)) (D.inv (s (D.wmul (D.wmul w1 w2) y)))
  let e2y := D.mul (D.mul (s w2) (s y)) (D.inv (s (D.wmul w2 y)))
  let e1_2y := D.mul (D.mul (s w1) (s (D.wmul w2 y))) (D.inv (s (D.wmul w1 (D.wmul w2 y))))
  have he12 : D.proj e12 = D.wone := proj_cocycle D s hs w1 w2
  have he12y : D.proj e12y = D.wone := proj_cocycle D s hs (D.wmul w1 w2) y
  have he2y : D.proj e2y = D.wone := proj_cocycle D s hs w2 y
  have he1_2y : D.proj e1_2y = D.wone := proj_cocycle D s hs w1 (D.wmul w2 y)
  have hconj_proj : D.proj (D.mul (D.mul (s w1) e2y) (D.inv (s w1))) = D.wone := by
    rw [D.proj_mul, D.proj_mul, proj_inv, he2y, wmul_one, wmul_inv]
  have hmul_eq : D.mul e12 e12y = D.mul (D.mul (D.mul (s w1) e2y) (D.inv (s w1))) e1_2y := by
    have hL : D.mul e12 e12y =
        D.mul (D.mul (D.mul (s w1) (s w2)) (s y)) (D.inv (s (D.wmul (D.wmul w1 w2) y))) := by
      simp only [e12, e12y]
      rw [D.mul_assoc (D.mul (s w1) (s w2)),
        ← D.mul_assoc (D.inv (s (D.wmul w1 w2))),
        ← D.mul_assoc (D.inv (s (D.wmul w1 w2))),
        D.inv_mul, D.one_mul, ← D.mul_assoc]
    have hR : D.mul (D.mul (D.mul (s w1) e2y) (D.inv (s w1))) e1_2y =
        D.mul (D.mul (D.mul (s w1) (s w2)) (s y)) (D.inv (s (D.wmul w1 (D.wmul w2 y)))) := by
      simp only [e2y, e1_2y]
      rw [D.mul_assoc (D.mul (s w1) _),
        ← D.mul_assoc (D.inv (s w1)),
        ← D.mul_assoc (D.inv (s w1)),
        D.inv_mul, D.one_mul,
        D.mul_assoc (s w1),
        ← D.mul_assoc (D.mul (D.mul (s w2) (s y)) _),
        D.mul_assoc (D.mul (s w2) (s y)),
        D.inv_mul, mul_one, ← D.mul_assoc, ← D.mul_assoc]
    rw [hL, hR, D.wmul_assoc]
  have hprojL : D.proj (D.mul e12 e12y) = D.wone := by
    rw [D.proj_mul, he12, he12y, D.wone_mul]
  have hprojR : D.proj (D.mul (D.mul (D.mul (s w1) e2y) (D.inv (s w1))) e1_2y) = D.wone := by
    rw [← hmul_eq]
    exact hprojL
  have hnu_eq : D.nu (D.mul e12 e12y) hprojL =
      D.nu (D.mul (D.mul (D.mul (s w1) e2y) (D.inv (s w1))) e1_2y) hprojR :=
    nu_congr D hmul_eq hprojL hprojR
  rw [D.nu_mul e12 e12y he12 he12y hprojL,
    D.nu_mul _ e1_2y hconj_proj he1_2y hprojR,
    D.nu_conj (s w1) e2y he2y hconj_proj, hs w1] at hnu_eq
  exact hnu_eq

private def avgCochain (D : BruhatTitsData) (s : D.W → D.N)
    (hs : ∀ w, D.proj (s w) = w) (w : D.W) : D.V :=
  D.vdiv D.wElems.length (wElems_length_pos D) (listSum D (D.wElems.map (fun y => cocycleVal D s hs w y)))

private theorem coboundary_identity (D : BruhatTitsData) (s : D.W → D.N)
    (hs : ∀ w, D.proj (s w) = w) (w1 w2 : D.W) :
    D.vadd (cocycleVal D s hs w1 w2) (avgCochain D s hs (D.wmul w1 w2)) =
      D.vadd (D.wAct w1 (avgCochain D s hs w2)) (avgCochain D s hs w1) := by
  have hsum :
      D.vadd (natVSMul D.vadd D.vzero D.wElems.length (cocycleVal D s hs w1 w2))
        (listSum D (D.wElems.map (fun y => cocycleVal D s hs (D.wmul w1 w2) y))) =
      D.vadd (D.wAct w1 (listSum D (D.wElems.map (fun y => cocycleVal D s hs w2 y))))
        (listSum D (D.wElems.map (fun y => cocycleVal D s hs w1 y))) := by
    rw [← listSum_map_const D D.wElems (cocycleVal D s hs w1 w2),
      ← listSum_map_add,
      wAct_listSum,
      ← listSum_wElems_shift D w2 (fun y => cocycleVal D s hs w1 y),
      ← listSum_map_add]
    congr 1
    exact list_map_congr D.wElems _ _ (fun y => cocycle_identity D s hs w1 w2 y)
  have hdiv := congrArg (D.vdiv D.wElems.length (wElems_length_pos D)) hsum
  rw [vdiv_add, vdiv_natVSMul, vdiv_add, ← vdiv_wAct] at hdiv
  exact hdiv

private theorem avgCochain_one (D : BruhatTitsData) (s : D.W → D.N)
    (hs : ∀ w, D.proj (s w) = w) :
    avgCochain D s hs D.wone = D.nu (s D.wone) (hs D.wone) := by
  have hc : ∀ y : D.W, cocycleVal D s hs D.wone y = D.nu (s D.wone) (hs D.wone) := by
    intro y
    unfold cocycleVal
    have heq : D.mul (D.mul (s D.wone) (s y)) (D.inv (s (D.wmul D.wone y))) = s D.wone := by
      rw [D.wone_mul, D.mul_assoc, mul_inv, mul_one]
    exact nu_congr D heq (proj_cocycle D s hs D.wone y) (hs D.wone)
  unfold avgCochain
  have hmap : D.wElems.map (fun y => cocycleVal D s hs D.wone y) =
      D.wElems.map (fun _ => D.nu (s D.wone) (hs D.wone)) := by
    exact list_map_congr D.wElems _ _ hc
  rw [hmap, listSum_map_const, vdiv_natVSMul]

private def mkAffineAction (D : BruhatTitsData) (s : D.W → D.N)
    (hs : ∀ w, D.proj (s w) = w) : AffineAction D where
  act n v :=
    D.vadd (D.wAct (D.proj n) v)
      (D.vadd (D.nu (D.mul n (D.inv (s (D.proj n)))) (proj_torus_part D s hs n))
        (avgCochain D s hs (D.proj n)))
  act_one v := by
    have h1 : D.proj D.one = D.wone := proj_one D
    have h2 : D.vadd (D.nu (D.mul D.one (D.inv (s (D.proj D.one)))) (proj_torus_part D s hs D.one))
        (D.nu (s (D.proj D.one)) (by rw [hs, h1])) = D.vzero := by
      have hmul : D.mul (D.mul D.one (D.inv (s (D.proj D.one)))) (s (D.proj D.one)) = D.one := by
        rw [D.one_mul, D.inv_mul]
      have hp : D.proj (D.mul (D.mul D.one (D.inv (s (D.proj D.one)))) (s (D.proj D.one))) = D.wone := by
        rw [hmul]; exact proj_one D
      rw [← D.nu_mul _ _ (proj_torus_part D s hs D.one) (by rw [hs, h1]) hp]
      have hnu : D.nu (D.mul (D.mul D.one (D.inv (s (D.proj D.one)))) (s (D.proj D.one))) hp =
          D.nu D.one (proj_one D) :=
        nu_congr D hmul hp (proj_one D)
      rw [hnu, nu_one]
    have hsp1 : D.proj (s (D.proj D.one)) = D.wone := by rw [hs, h1]
    have h3 : avgCochain D s hs (D.proj D.one) = D.nu (s (D.proj D.one)) hsp1 :=
      calc avgCochain D s hs (D.proj D.one)
          = avgCochain D s hs D.wone := congrArg (avgCochain D s hs) h1
      _ = D.nu (s D.wone) (hs D.wone) := avgCochain_one D s hs
      _ = D.nu (s (D.proj D.one)) hsp1 := nu_congr D (congrArg s h1).symm (hs D.wone) hsp1
    rw [h3, h2, h1, D.wAct_one, vadd_zero]
  act_mul n1 n2 v := by
    let w1 := D.proj n1
    let w2 := D.proj n2
    let t1 := D.mul n1 (D.inv (s w1))
    let t2 := D.mul n2 (D.inv (s w2))
    let c12 := D.mul (D.mul (s w1) (s w2)) (D.inv (s (D.wmul w1 w2)))
    have ht1 : D.proj t1 = D.wone := proj_torus_part D s hs n1
    have ht2 : D.proj t2 = D.wone := proj_torus_part D s hs n2
    have hc12 : D.proj c12 = D.wone := proj_cocycle D s hs w1 w2
    have hconj_p : D.proj (D.mul (D.mul (s w1) t2) (D.inv (s w1))) = D.wone := by
      rw [D.proj_mul, D.proj_mul, proj_inv, ht2, wmul_one, wmul_inv]
    have hdecomp : D.mul (D.mul n1 n2) (D.inv (s (D.proj (D.mul n1 n2)))) =
        D.mul t1 (D.mul (D.mul (D.mul (s w1) t2) (D.inv (s w1))) c12) := by
      have hp12 : D.proj (D.mul n1 n2) = D.wmul w1 w2 := D.proj_mul n1 n2
      rw [hp12]
      simp only [t1, t2, c12]
      have hR1 : D.mul (D.mul (D.mul (s w1) (D.mul n2 (D.inv (s w2)))) (D.inv (s w1)))
            (D.mul (D.mul (s w1) (s w2)) (D.inv (s (D.wmul w1 w2)))) =
          D.mul (D.mul (s w1) n2) (D.inv (s (D.wmul w1 w2))) := by
        rw [D.mul_assoc (D.mul (s w1) _),
          ← D.mul_assoc (D.inv (s w1)),
          ← D.mul_assoc (D.inv (s w1)),
          D.inv_mul, D.one_mul,
          D.mul_assoc (s w1),
          ← D.mul_assoc (D.mul n2 (D.inv (s w2))),
          D.mul_assoc n2, D.inv_mul, mul_one, ← D.mul_assoc]
      rw [hR1]
      symm
      rw [D.mul_assoc n1, ← D.mul_assoc (D.inv (s w1)),
        ← D.mul_assoc (D.inv (s w1)), D.inv_mul, D.one_mul, ← D.mul_assoc]
    have hRHS_p : D.proj (D.mul (D.mul (D.mul (s w1) t2) (D.inv (s w1))) c12) = D.wone := by
      rw [D.proj_mul, hconj_p, hc12, D.wone_mul]
    have htot_p : D.proj (D.mul t1 (D.mul (D.mul (D.mul (s w1) t2) (D.inv (s w1))) c12)) = D.wone := by
      rw [D.proj_mul, ht1, hRHS_p, D.wone_mul]
    have hnu : D.nu (D.mul (D.mul n1 n2) (D.inv (s (D.proj (D.mul n1 n2)))))
          (proj_torus_part D s hs (D.mul n1 n2)) =
        D.vadd (D.nu t1 ht1) (D.vadd (D.wAct w1 (D.nu t2 ht2)) (cocycleVal D s hs w1 w2)) := by
      have hEq : D.nu (D.mul (D.mul n1 n2) (D.inv (s (D.proj (D.mul n1 n2)))))
            (proj_torus_part D s hs (D.mul n1 n2)) =
          D.nu (D.mul t1 (D.mul (D.mul (D.mul (s w1) t2) (D.inv (s w1))) c12)) htot_p :=
        nu_congr D hdecomp (proj_torus_part D s hs (D.mul n1 n2)) htot_p
      rw [hEq, D.nu_mul t1 _ ht1 hRHS_p htot_p, D.nu_mul _ c12 hconj_p hc12 hRHS_p,
        D.nu_conj (s w1) t2 ht2 hconj_p, hs w1]
      rfl
    have htrans :
        D.vadd (D.nu (D.mul (D.mul n1 n2) (D.inv (s (D.proj (D.mul n1 n2)))))
            (proj_torus_part D s hs (D.mul n1 n2)))
          (avgCochain D s hs (D.proj (D.mul n1 n2))) =
        D.vadd (D.wAct w1 (D.vadd (D.nu t2 ht2) (avgCochain D s hs w2)))
          (D.vadd (D.nu t1 ht1) (avgCochain D s hs w1)) := by
      rw [hnu, D.proj_mul, D.wAct_add]
      change D.vadd (D.vadd (D.nu t1 ht1) (D.vadd (D.wAct w1 (D.nu t2 ht2)) (cocycleVal D s hs w1 w2)))
            (avgCochain D s hs (D.wmul w1 w2)) =
          D.vadd (D.vadd (D.wAct w1 (D.nu t2 ht2)) (D.wAct w1 (avgCochain D s hs w2)))
            (D.vadd (D.nu t1 ht1) (avgCochain D s hs w1))
      rw [D.vadd_assoc (D.nu t1 ht1), D.vadd_assoc (D.wAct w1 (D.nu t2 ht2)),
        coboundary_identity D s hs w1 w2]
      rw [D.vadd_comm (D.nu t1 ht1), D.vadd_assoc (D.wAct w1 (D.nu t2 ht2)),
        D.vadd_assoc (D.wAct w1 (avgCochain D s hs w2)),
        D.vadd_comm (avgCochain D s hs w1) (D.nu t1 ht1),
        ← D.vadd_assoc (D.wAct w1 (D.nu t2 ht2)) (D.wAct w1 (avgCochain D s hs w2))]
    rw [htrans, D.proj_mul, D.wAct_mul]
    rw [D.wAct_add (D.proj n1) (D.wAct (D.proj n2) v), D.vadd_assoc]
  is_affine_lin n v := by
    rw [wAct_zero, D.vzero_add]
  torus_trans t ht v := by
    have hsp : D.proj (s (D.proj t)) = D.wone := by rw [hs, ht]
    have havg : avgCochain D s hs (D.proj t) = D.nu (s (D.proj t)) hsp :=
      calc avgCochain D s hs (D.proj t)
          = avgCochain D s hs D.wone := congrArg (avgCochain D s hs) ht
      _ = D.nu (s D.wone) (hs D.wone) := avgCochain_one D s hs
      _ = D.nu (s (D.proj t)) hsp := nu_congr D (congrArg s ht).symm (hs D.wone) hsp
    have hmul : D.mul (D.mul t (D.inv (s (D.proj t)))) (s (D.proj t)) = t := by
      rw [D.mul_assoc, D.inv_mul, mul_one]
    have hp : D.proj (D.mul (D.mul t (D.inv (s (D.proj t)))) (s (D.proj t))) = D.wone := by
      rw [hmul]; exact ht
    have hsum : D.vadd (D.nu (D.mul t (D.inv (s (D.proj t)))) (proj_torus_part D s hs t))
        (D.nu (s (D.proj t)) hsp) = D.nu t ht := by
      rw [← D.nu_mul _ _ (proj_torus_part D s hs t) hsp hp]
      exact nu_congr D hmul hp ht
    rw [havg, hsum, ht, D.wAct_one]

private theorem kernel_eq_maxCompact (D : BruhatTitsData) (rho : AffineAction D) (n : D.N) :
    (∀ v : D.V, rho.act n v = v) ↔ InMaxCompact D n := by
  constructor
  · intro hfix
    have h0 : rho.act n D.vzero = D.vzero := hfix D.vzero
    have hlin : ∀ v : D.V, D.wAct (D.proj n) v = v := by
      intro v
      have hv := hfix v
      rw [rho.is_affine_lin, h0, vadd_zero] at hv
      exact hv
    have hp : D.proj n = D.wone := D.wAct_faithful (D.proj n) hlin
    refine ⟨hp, ?_⟩
    have ht := rho.torus_trans n hp D.vzero
    rw [h0, D.vzero_add] at ht
    exact ht.symm
  · rintro ⟨hp, hnu⟩ v
    rw [rho.torus_trans n hp v, hnu, vadd_zero]

private theorem uniqueness_up_to_translation (D : BruhatTitsData)
    (rho1 rho2 : AffineAction D) :
    ∃ v0 : D.V,
      (∀ (n : D.N) (v : D.V),
        rho2.act n v = D.vadd (rho1.act n (D.vadd v (D.vneg v0))) v0) ∧
      ((∀ u : D.V, (∀ w : D.W, D.wAct w u = u) → u = D.vzero) →
        ∀ v1 : D.V,
          (∀ (n : D.N) (v : D.V),
            rho2.act n v = D.vadd (rho1.act n (D.vadd v (D.vneg v1))) v1) →
          v1 = v0) := by
  rcases exists_section D with ⟨s, hs⟩
  let delta : D.N → D.V := fun n => D.vadd (rho2.act n D.vzero) (D.vneg (rho1.act n D.vzero))
  have hdelta_mul : ∀ n1 n2 : D.N,
      delta (D.mul n1 n2) = D.vadd (D.wAct (D.proj n1) (delta n2)) (delta n1) := by
    intro n1 n2
    simp only [delta]
    rw [rho2.act_mul, rho2.is_affine_lin n1, rho1.act_mul, rho1.is_affine_lin n1,
      vneg_vadd, D.wAct_add, wAct_neg]
    rw [D.vadd_assoc, ← D.vadd_assoc (rho2.act n1 D.vzero) (D.vneg (D.wAct (D.proj n1) (rho1.act n2 D.vzero))),
      D.vadd_comm (rho2.act n1 D.vzero) (D.vneg (D.wAct (D.proj n1) (rho1.act n2 D.vzero))),
      D.vadd_assoc (D.vneg (D.wAct (D.proj n1) (rho1.act n2 D.vzero))), ← D.vadd_assoc]
  have hdelta_torus : ∀ (t : D.N), D.proj t = D.wone → delta t = D.vzero := by
    intro t ht
    simp only [delta]
    rw [rho2.torus_trans t ht D.vzero, rho1.torus_trans t ht D.vzero, D.vadd_neg]
  have hdelta_proj : ∀ n1 n2 : D.N, D.proj n1 = D.proj n2 → delta n1 = delta n2 := by
    intro n1 n2 hp
    have ht_p : D.proj (D.mul n1 (D.inv n2)) = D.wone := by
      rw [D.proj_mul, proj_inv, hp, wmul_inv]
    have hmul : D.mul (D.mul n1 (D.inv n2)) n2 = n1 := by
      rw [D.mul_assoc, D.inv_mul, mul_one]
    have h := hdelta_mul (D.mul n1 (D.inv n2)) n2
    rw [hmul, ht_p, D.wAct_one, hdelta_torus _ ht_p, vadd_zero] at h
    exact h
  let dW : D.W → D.V := fun w => delta (s w)
  have hdW_eq : ∀ n : D.N, delta n = dW (D.proj n) := by
    intro n
    exact hdelta_proj n (s (D.proj n)) (hs (D.proj n)).symm
  have hdW_cocycle : ∀ w1 w2 : D.W,
      dW (D.wmul w1 w2) = D.vadd (D.wAct w1 (dW w2)) (dW w1) := by
    intro w1 w2
    have h1 : dW (D.wmul w1 w2) = delta (D.mul (s w1) (s w2)) := by
      rw [hdW_eq (D.mul (s w1) (s w2)), D.proj_mul, hs, hs]
    rw [h1, hdelta_mul, hs]
  let v0 : D.V := D.vdiv D.wElems.length (wElems_length_pos D) (listSum D (D.wElems.map dW))
  have hv0_cobound : ∀ w : D.W, D.vadd (D.wAct w v0) (dW w) = v0 := by
    intro w
    have hsum :
        D.vadd (D.wAct w (listSum D (D.wElems.map dW)))
          (natVSMul D.vadd D.vzero D.wElems.length (dW w)) =
        listSum D (D.wElems.map dW) := by
      rw [wAct_listSum, ← listSum_map_const D D.wElems (dW w), ← listSum_map_add,
        ← listSum_wElems_shift D w dW]
      congr 1
      exact list_map_congr D.wElems _ _ (fun y => (hdW_cocycle w y).symm)
    have hdiv := congrArg (D.vdiv D.wElems.length (wElems_length_pos D)) hsum
    rw [vdiv_add, ← vdiv_wAct, vdiv_natVSMul] at hdiv
    exact hdiv
  have hconj0 : ∀ (n : D.N) (v : D.V),
      rho2.act n v = D.vadd (rho1.act n (D.vadd v (D.vneg v0))) v0 := by
    intro n v
    have h1 : D.vadd (D.wAct (D.proj n) v0) (delta n) = v0 := by
      rw [hdW_eq]
      exact hv0_cobound (D.proj n)
    have hdelta_val : delta n = D.vadd v0 (D.vneg (D.wAct (D.proj n) v0)) := by
      apply vadd_left_cancel D (u := D.wAct (D.proj n) v0)
      rw [h1, D.vadd_comm v0, ← D.vadd_assoc, D.vadd_neg, D.vzero_add]
    have h2 : rho2.act n D.vzero =
        D.vadd (rho1.act n D.vzero) (D.vadd v0 (D.vneg (D.wAct (D.proj n) v0))) := by
      have h0 : D.vadd (rho2.act n D.vzero) (D.vneg (rho1.act n D.vzero)) =
          D.vadd v0 (D.vneg (D.wAct (D.proj n) v0)) := hdelta_val
      have h3 := congrArg (fun x => D.vadd x (rho1.act n D.vzero)) h0
      rw [D.vadd_assoc, vneg_add, vadd_zero, D.vadd_comm] at h3
      exact h3
    rw [rho2.is_affine_lin n v, rho1.is_affine_lin n (D.vadd v (D.vneg v0)),
      D.wAct_add, wAct_neg, h2]
    rw [D.vadd_assoc (D.wAct (D.proj n) v) (D.vneg (D.wAct (D.proj n) v0)),
      D.vadd_assoc (D.wAct (D.proj n) v),
      D.vadd_comm (D.vneg (D.wAct (D.proj n) v0)),
      D.vadd_assoc (rho1.act n D.vzero) (D.vneg (D.wAct (D.proj n) v0)) v0,
      D.vadd_comm (D.vneg (D.wAct (D.proj n) v0)) v0,
      ← D.vadd_assoc (rho1.act n D.vzero) v0,
      ← D.vadd_assoc (D.wAct (D.proj n) v)]
  refine ⟨v0, hconj0, ?_⟩
  · intro hfixed v1 hv1
    apply eq_of_vadd_vneg_eq_zero D
    apply hfixed
    intro w
    have h0 := hv1 (s w) D.vzero
    rw [hconj0 (s w) D.vzero,
      rho1.is_affine_lin (s w) (D.vadd D.vzero (D.vneg v0)),
      rho1.is_affine_lin (s w) (D.vadd D.vzero (D.vneg v1)),
      D.vzero_add, D.vzero_add, wAct_neg, wAct_neg, hs w] at h0
    have hdiff : D.vadd (D.vneg (D.wAct w v0)) v0 = D.vadd (D.vneg (D.wAct w v1)) v1 := by
      apply vadd_left_cancel D (u := rho1.act (s w) D.vzero)
      rw [← D.vadd_assoc, D.vadd_comm (rho1.act (s w) D.vzero) (D.vneg (D.wAct w v0)),
        ← D.vadd_assoc, D.vadd_comm (rho1.act (s w) D.vzero) (D.vneg (D.wAct w v1))]
      exact h0
    rw [D.wAct_add, wAct_neg]
    apply eq_of_vadd_vneg_eq_zero D
    have hstep := congrArg (fun x => D.vadd x (D.vadd (D.wAct w v1) (D.vneg v0))) hdiff
    have hL : D.vadd (D.vadd (D.vneg (D.wAct w v0)) v0) (D.vadd (D.wAct w v1) (D.vneg v0)) =
        D.vadd (D.wAct w v1) (D.vneg (D.wAct w v0)) := by
      rw [D.vadd_assoc, ← D.vadd_assoc v0 (D.wAct w v1), D.vadd_comm v0 (D.wAct w v1),
        D.vadd_assoc (D.wAct w v1) v0 (D.vneg v0), D.vadd_neg, vadd_zero, D.vadd_comm]
    have hR : D.vadd (D.vadd (D.vneg (D.wAct w v1)) v1) (D.vadd (D.wAct w v1) (D.vneg v0)) =
        D.vadd v1 (D.vneg v0) := by
      rw [D.vadd_assoc, ← D.vadd_assoc v1 (D.wAct w v1), D.vadd_comm v1 (D.wAct w v1),
        D.vadd_assoc (D.wAct w v1) v1 (D.vneg v0),
        ← D.vadd_assoc (D.vneg (D.wAct w v1)) (D.wAct w v1), vneg_add, D.vzero_add]
    rw [hL, hR] at hstep
    rw [hstep, D.vadd_neg]

private theorem pinning_specialization (D : BruhatTitsData) (s : D.W → D.N)
    (hs : ∀ w : D.W, D.proj (s w) = w)
    (hpin : ∀ w1 w2 : D.W,
      InMaxCompact D (D.mul (D.mul (s w1) (s w2)) (D.inv (s (D.wmul w1 w2))))) :
    ∃ rho_s : AffineAction D,
      (∀ w : D.W, rho_s.act (s w) D.vzero = D.vzero) ∧
      (∀ (t : D.N) (ht : D.proj t = D.wone) (w : D.W) (v : D.V),
        rho_s.act (D.mul t (s w)) v = D.vadd (D.wAct w v) (D.nu t ht)) := by
  have hc0 : ∀ w1 w2 : D.W, cocycleVal D s hs w1 w2 = D.vzero := by
    intro w1 w2
    rcases hpin w1 w2 with ⟨_, hnu⟩
    exact hnu
  have havg0 : ∀ w : D.W, avgCochain D s hs w = D.vzero := by
    intro w
    unfold avgCochain
    have hmap : D.wElems.map (fun y => cocycleVal D s hs w y) = D.wElems.map (fun _ => D.vzero) := by
      exact list_map_congr D.wElems _ _ (fun y => hc0 w y)
    rw [hmap, listSum_map_const, vdiv_natVSMul]
  let rho_s := mkAffineAction D s hs
  refine ⟨rho_s, ?_, ?_⟩
  · intro w
    show D.vadd (D.wAct (D.proj (s w)) D.vzero)
      (D.vadd (D.nu (D.mul (s w) (D.inv (s (D.proj (s w))))) (proj_torus_part D s hs (s w)))
        (avgCochain D s hs (D.proj (s w)))) = D.vzero
    rw [wAct_zero, D.vzero_add, havg0, vadd_zero]
    have hmul : D.mul (s w) (D.inv (s (D.proj (s w)))) = D.one := by
      rw [hs w, mul_inv]
    have hnu : D.nu (D.mul (s w) (D.inv (s (D.proj (s w))))) (proj_torus_part D s hs (s w)) =
        D.nu D.one (proj_one D) :=
      nu_congr D hmul (proj_torus_part D s hs (s w)) (proj_one D)
    rw [hnu, nu_one]
  · intro t ht w v
    rw [rho_s.act_mul, rho_s.torus_trans t ht, rho_s.is_affine_lin (s w) v, hs w]
    have hfix : rho_s.act (s w) D.vzero = D.vzero := by
      show D.vadd (D.wAct (D.proj (s w)) D.vzero)
        (D.vadd (D.nu (D.mul (s w) (D.inv (s (D.proj (s w))))) (proj_torus_part D s hs (s w)))
          (avgCochain D s hs (D.proj (s w)))) = D.vzero
      rw [wAct_zero, D.vzero_add, havg0, vadd_zero]
      have hmul : D.mul (s w) (D.inv (s (D.proj (s w)))) = D.one := by
        rw [hs w, mul_inv]
      have hnu : D.nu (D.mul (s w) (D.inv (s (D.proj (s w))))) (proj_torus_part D s hs (s w)) =
          D.nu D.one (proj_one D) :=
        nu_congr D hmul (proj_torus_part D s hs (s w)) (proj_one D)
      rw [hnu, nu_one]
    rw [hfix, vadd_zero]

private theorem main_proof :
    ∀ (D : BruhatTitsData),
      (∃ rho : AffineAction D,
        ∀ n : D.N, (∀ v : D.V, rho.act n v = v) ↔ InMaxCompact D n) ∧
      (∀ rho1 rho2 : AffineAction D,
        ∃ v0 : D.V,
          (∀ (n : D.N) (v : D.V),
            rho2.act n v = D.vadd (rho1.act n (D.vadd v (D.vneg v0))) v0) ∧
          ((∀ u : D.V, (∀ w : D.W, D.wAct w u = u) → u = D.vzero) →
            ∀ v1 : D.V,
              (∀ (n : D.N) (v : D.V),
                rho2.act n v = D.vadd (rho1.act n (D.vadd v (D.vneg v1))) v1) →
              v1 = v0)) ∧
      (∀ (s : D.W → D.N),
        (∀ w : D.W, D.proj (s w) = w) →
        (∀ w1 w2 : D.W,
          InMaxCompact D (D.mul (D.mul (s w1) (s w2)) (D.inv (s (D.wmul w1 w2))))) →
        ∃ rho_s : AffineAction D,
          (∀ w : D.W, rho_s.act (s w) D.vzero = D.vzero) ∧
          (∀ (t : D.N) (ht : D.proj t = D.wone) (w : D.W) (v : D.V),
            rho_s.act (D.mul t (s w)) v = D.vadd (D.wAct w v) (D.nu t ht))) := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · rcases exists_section D with ⟨s, hs⟩
    let rho := mkAffineAction D s hs
    exact ⟨rho, kernel_eq_maxCompact D rho⟩
  · exact uniqueness_up_to_translation D
  · exact pinning_specialization D

end BruhatTitsConstruction

end OMA.S_mo_364375

theorem OMA.solution : type_of% @OMA.S_mo_364375.main :=
  OMA.S_mo_364375.main_proof
