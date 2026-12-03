import OMAStatements.S_arxiv_1907_03271

open OMA.S_arxiv_1907_03271

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03271.main := by
  intro a b c d e f g h ha _ _ _ _ _ _ hh
  let x := b-g
  let y := c-f
  let z := d-e
  let u := b+g
  let v := c+f
  let w := d+e
  have he : 12*titsThree a b c d e f g h =
      (2*(x+y+z)-3*(a-h))^2 + 3*(a^2+h^2) + 18*a*h +
        (x-y)^2+(x-z)^2+(y-z)^2+3*((u-v)^2+(u-w)^2+(v-w)^2) := by
    dsimp [titsThree,x,y,z,u,v,w]
    ring
  have hp : 0 ≤ 12*titsThree a b c d e f g h := by
    rw [he]
    have : 0 ≤ 18*a*h := mul_nonneg (mul_nonneg (by decide) ha) hh
    positivity
  omega
