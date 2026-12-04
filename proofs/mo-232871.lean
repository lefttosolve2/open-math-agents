import OMAStatements.S_mo_232871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    apply Prod.ext
    · change (p + q).1 + (p + q).1 - (p + q).2 = (p.1 + p.1 - p.2) + (q.1 + q.1 - q.2)
      simp only [Prod.fst_add, Prod.snd_add]
      abel
    · change (p + q).1 = p.1 + q.1
      rfl
  · intro x
    apply Prod.ext
    · change x + x - x = x
      abel
    · rfl
  · intro f h
    have h1 : (0 : G) = f u := congrArg Prod.snd (congrFun h ((0 : G), u))
    have h2 : u = f u := congrArg Prod.snd (congrFun h (u, u))
    apply hu
    have h3 : u = 0 := by rw [h2, ← h1]
    rw [h3, add_zero]
  · intro f h
    have h1 : u + u - 0 = f 0 := congrArg Prod.fst (congrFun h (u, (0 : G)))
    have h2 : (0 : G) = f 0 := congrArg Prod.snd (congrFun h ((0 : G), (0 : G)))
    apply hu
    rw [sub_zero] at h1
    rw [h1, ← h2]
