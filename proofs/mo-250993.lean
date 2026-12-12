import OMAStatements.S_mo_250993
import Mathlib

open OMA.S_mo_250993
theorem OMA.solution : type_of% @OMA.S_mo_250993.main := by
  intro K _ R S m n hm h hn z hz
  obtain ⟨x,hx,y,hy,hyn,he⟩ := hz
  obtain ⟨a,ha,b,hb,hbm,hab⟩ := h x hx
  obtain ⟨c,hc,d,hd,hdm,hcd⟩ := h y hy
  refine ⟨d*a,R.mul_mem hd ha,b*c,R.mul_mem hb hc,
    hm b hb c hc hbm (hn d hd c hc y hy hdm hcd hyn),?_⟩
  rw [← hab,← hcd,← he]
  ring
