import OMAReductions.R_oeis_a066065_R1
import Mathlib

private theorem dq3 : Nat.digits 10 3 = [3] :=
  Nat.digits_ofDigits 10 (by norm_num) [3] (by decide) (by decide)
private theorem dq7 : Nat.digits 10 7 = [7] :=
  Nat.digits_ofDigits 10 (by norm_num) [7] (by decide) (by decide)
private theorem dq11 : Nat.digits 10 11 = [1, 1] :=
  Nat.digits_ofDigits 10 (by norm_num) [1, 1] (by decide) (by decide)
private theorem dq13 : Nat.digits 10 13 = [3, 1] :=
  Nat.digits_ofDigits 10 (by norm_num) [3, 1] (by decide) (by decide)
private theorem dq17 : Nat.digits 10 17 = [7, 1] :=
  Nat.digits_ofDigits 10 (by norm_num) [7, 1] (by decide) (by decide)
private theorem dq19 : Nat.digits 10 19 = [9, 1] :=
  Nat.digits_ofDigits 10 (by norm_num) [9, 1] (by decide) (by decide)
private theorem dq23 : Nat.digits 10 23 = [3, 2] :=
  Nat.digits_ofDigits 10 (by norm_num) [3, 2] (by decide) (by decide)
private theorem dq29 : Nat.digits 10 29 = [9, 2] :=
  Nat.digits_ofDigits 10 (by norm_num) [9, 2] (by decide) (by decide)
private theorem dq31 : Nat.digits 10 31 = [1, 3] :=
  Nat.digits_ofDigits 10 (by norm_num) [1, 3] (by decide) (by decide)
private theorem dq37 : Nat.digits 10 37 = [7, 3] :=
  Nat.digits_ofDigits 10 (by norm_num) [7, 3] (by decide) (by decide)
private theorem dq41 : Nat.digits 10 41 = [1, 4] :=
  Nat.digits_ofDigits 10 (by norm_num) [1, 4] (by decide) (by decide)
private theorem dq43 : Nat.digits 10 43 = [3, 4] :=
  Nat.digits_ofDigits 10 (by norm_num) [3, 4] (by decide) (by decide)
private theorem dq47 : Nat.digits 10 47 = [7, 4] :=
  Nat.digits_ofDigits 10 (by norm_num) [7, 4] (by decide) (by decide)
private theorem dq61 : Nat.digits 10 61 = [1, 6] :=
  Nat.digits_ofDigits 10 (by norm_num) [1, 6] (by decide) (by decide)
private theorem dq71 : Nat.digits 10 71 = [1, 7] :=
  Nat.digits_ofDigits 10 (by norm_num) [1, 7] (by decide) (by decide)
private theorem dq131 : Nat.digits 10 131 = [1, 3, 1] :=
  Nat.digits_ofDigits 10 (by norm_num) [1, 3, 1] (by decide) (by decide)

private theorem cc5 : OMA.S_oeis_a066065.concat 5 3 = 53 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc7 : OMA.S_oeis_a066065.concat 7 3 = 73 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc11 : OMA.S_oeis_a066065.concat 11 3 = 113 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc13 : OMA.S_oeis_a066065.concat 13 7 = 137 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc17 : OMA.S_oeis_a066065.concat 17 3 = 173 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc19 : OMA.S_oeis_a066065.concat 19 3 = 193 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc23 : OMA.S_oeis_a066065.concat 23 3 = 233 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc29 : OMA.S_oeis_a066065.concat 29 3 = 293 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc31 : OMA.S_oeis_a066065.concat 31 3 = 313 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc37 : OMA.S_oeis_a066065.concat 37 3 = 373 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc41 : OMA.S_oeis_a066065.concat 41 11 = 4111 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc43 : OMA.S_oeis_a066065.concat 43 3 = 433 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc47 : OMA.S_oeis_a066065.concat 47 23 = 4723 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc53 : OMA.S_oeis_a066065.concat 53 23 = 5323 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc59 : OMA.S_oeis_a066065.concat 59 3 = 593 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc61 : OMA.S_oeis_a066065.concat 61 3 = 613 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc67 : OMA.S_oeis_a066065.concat 67 3 = 673 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc71 : OMA.S_oeis_a066065.concat 71 29 = 7129 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq29]; rfl
private theorem cc73 : OMA.S_oeis_a066065.concat 73 3 = 733 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc79 : OMA.S_oeis_a066065.concat 79 7 = 797 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc83 : OMA.S_oeis_a066065.concat 83 11 = 8311 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc89 : OMA.S_oeis_a066065.concat 89 23 = 8923 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc97 : OMA.S_oeis_a066065.concat 97 7 = 977 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc101 : OMA.S_oeis_a066065.concat 101 3 = 1013 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc103 : OMA.S_oeis_a066065.concat 103 3 = 1033 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc107 : OMA.S_oeis_a066065.concat 107 11 = 10711 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc109 : OMA.S_oeis_a066065.concat 109 3 = 1093 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc113 : OMA.S_oeis_a066065.concat 113 11 = 11311 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc127 : OMA.S_oeis_a066065.concat 127 7 = 1277 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc131 : OMA.S_oeis_a066065.concat 131 47 = 13147 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq47]; rfl
private theorem cc137 : OMA.S_oeis_a066065.concat 137 3 = 1373 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc139 : OMA.S_oeis_a066065.concat 139 13 = 13913 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq13]; rfl
private theorem cc149 : OMA.S_oeis_a066065.concat 149 3 = 1493 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc151 : OMA.S_oeis_a066065.concat 151 31 = 15131 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq31]; rfl
private theorem cc157 : OMA.S_oeis_a066065.concat 157 31 = 15731 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq31]; rfl
private theorem cc163 : OMA.S_oeis_a066065.concat 163 7 = 1637 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc167 : OMA.S_oeis_a066065.concat 167 29 = 16729 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq29]; rfl
private theorem cc173 : OMA.S_oeis_a066065.concat 173 3 = 1733 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc179 : OMA.S_oeis_a066065.concat 179 11 = 17911 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc181 : OMA.S_oeis_a066065.concat 181 19 = 18119 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq19]; rfl
private theorem cc191 : OMA.S_oeis_a066065.concat 191 3 = 1913 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc193 : OMA.S_oeis_a066065.concat 193 3 = 1933 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc197 : OMA.S_oeis_a066065.concat 197 3 = 1973 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc199 : OMA.S_oeis_a066065.concat 199 3 = 1993 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc211 : OMA.S_oeis_a066065.concat 211 3 = 2113 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc223 : OMA.S_oeis_a066065.concat 223 7 = 2237 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc227 : OMA.S_oeis_a066065.concat 227 3 = 2273 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc229 : OMA.S_oeis_a066065.concat 229 3 = 2293 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc233 : OMA.S_oeis_a066065.concat 233 3 = 2333 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc239 : OMA.S_oeis_a066065.concat 239 3 = 2393 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc241 : OMA.S_oeis_a066065.concat 241 7 = 2417 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc251 : OMA.S_oeis_a066065.concat 251 11 = 25111 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc257 : OMA.S_oeis_a066065.concat 257 17 = 25717 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq17]; rfl
private theorem cc263 : OMA.S_oeis_a066065.concat 263 3 = 2633 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc269 : OMA.S_oeis_a066065.concat 269 3 = 2693 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc271 : OMA.S_oeis_a066065.concat 271 3 = 2713 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc277 : OMA.S_oeis_a066065.concat 277 7 = 2777 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc281 : OMA.S_oeis_a066065.concat 281 11 = 28111 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc283 : OMA.S_oeis_a066065.concat 283 3 = 2833 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc293 : OMA.S_oeis_a066065.concat 293 11 = 29311 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc307 : OMA.S_oeis_a066065.concat 307 13 = 30713 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq13]; rfl
private theorem cc311 : OMA.S_oeis_a066065.concat 311 23 = 31123 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc313 : OMA.S_oeis_a066065.concat 313 7 = 3137 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc317 : OMA.S_oeis_a066065.concat 317 23 = 31723 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc331 : OMA.S_oeis_a066065.concat 331 3 = 3313 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc337 : OMA.S_oeis_a066065.concat 337 3 = 3373 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc347 : OMA.S_oeis_a066065.concat 347 29 = 34729 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq29]; rfl
private theorem cc349 : OMA.S_oeis_a066065.concat 349 13 = 34913 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq13]; rfl
private theorem cc353 : OMA.S_oeis_a066065.concat 353 3 = 3533 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc359 : OMA.S_oeis_a066065.concat 359 3 = 3593 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc367 : OMA.S_oeis_a066065.concat 367 3 = 3673 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc373 : OMA.S_oeis_a066065.concat 373 3 = 3733 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc379 : OMA.S_oeis_a066065.concat 379 3 = 3793 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc383 : OMA.S_oeis_a066065.concat 383 3 = 3833 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc389 : OMA.S_oeis_a066065.concat 389 17 = 38917 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq17]; rfl
private theorem cc397 : OMA.S_oeis_a066065.concat 397 19 = 39719 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq19]; rfl
private theorem cc401 : OMA.S_oeis_a066065.concat 401 3 = 4013 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc409 : OMA.S_oeis_a066065.concat 409 3 = 4093 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc419 : OMA.S_oeis_a066065.concat 419 11 = 41911 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc421 : OMA.S_oeis_a066065.concat 421 7 = 4217 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc431 : OMA.S_oeis_a066065.concat 431 17 = 43117 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq17]; rfl
private theorem cc433 : OMA.S_oeis_a066065.concat 433 7 = 4337 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc439 : OMA.S_oeis_a066065.concat 439 7 = 4397 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc443 : OMA.S_oeis_a066065.concat 443 71 = 44371 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq71]; rfl
private theorem cc449 : OMA.S_oeis_a066065.concat 449 3 = 4493 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc457 : OMA.S_oeis_a066065.concat 457 37 = 45737 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq37]; rfl
private theorem cc461 : OMA.S_oeis_a066065.concat 461 41 = 46141 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq41]; rfl
private theorem cc463 : OMA.S_oeis_a066065.concat 463 7 = 4637 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc467 : OMA.S_oeis_a066065.concat 467 3 = 4673 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc479 : OMA.S_oeis_a066065.concat 479 3 = 4793 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc487 : OMA.S_oeis_a066065.concat 487 7 = 4877 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc491 : OMA.S_oeis_a066065.concat 491 17 = 49117 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq17]; rfl
private theorem cc499 : OMA.S_oeis_a066065.concat 499 3 = 4993 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc503 : OMA.S_oeis_a066065.concat 503 11 = 50311 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc509 : OMA.S_oeis_a066065.concat 509 23 = 50923 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc521 : OMA.S_oeis_a066065.concat 521 47 = 52147 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq47]; rfl
private theorem cc523 : OMA.S_oeis_a066065.concat 523 3 = 5233 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc541 : OMA.S_oeis_a066065.concat 541 3 = 5413 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc547 : OMA.S_oeis_a066065.concat 547 7 = 5477 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc557 : OMA.S_oeis_a066065.concat 557 3 = 5573 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc563 : OMA.S_oeis_a066065.concat 563 11 = 56311 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc569 : OMA.S_oeis_a066065.concat 569 3 = 5693 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc571 : OMA.S_oeis_a066065.concat 571 7 = 5717 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc577 : OMA.S_oeis_a066065.concat 577 13 = 57713 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq13]; rfl
private theorem cc587 : OMA.S_oeis_a066065.concat 587 11 = 58711 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc593 : OMA.S_oeis_a066065.concat 593 41 = 59341 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq41]; rfl
private theorem cc599 : OMA.S_oeis_a066065.concat 599 29 = 59929 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq29]; rfl
private theorem cc601 : OMA.S_oeis_a066065.concat 601 61 = 60161 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq61]; rfl
private theorem cc607 : OMA.S_oeis_a066065.concat 607 3 = 6073 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc613 : OMA.S_oeis_a066065.concat 613 3 = 6133 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc617 : OMA.S_oeis_a066065.concat 617 3 = 6173 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc619 : OMA.S_oeis_a066065.concat 619 7 = 6197 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc631 : OMA.S_oeis_a066065.concat 631 7 = 6317 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc641 : OMA.S_oeis_a066065.concat 641 23 = 64123 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc643 : OMA.S_oeis_a066065.concat 643 19 = 64319 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq19]; rfl
private theorem cc647 : OMA.S_oeis_a066065.concat 647 3 = 6473 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc653 : OMA.S_oeis_a066065.concat 653 23 = 65323 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc659 : OMA.S_oeis_a066065.concat 659 29 = 65929 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq29]; rfl
private theorem cc661 : OMA.S_oeis_a066065.concat 661 37 = 66137 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq37]; rfl
private theorem cc673 : OMA.S_oeis_a066065.concat 673 3 = 6733 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc677 : OMA.S_oeis_a066065.concat 677 23 = 67723 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc683 : OMA.S_oeis_a066065.concat 683 3 = 6833 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc691 : OMA.S_oeis_a066065.concat 691 7 = 6917 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc701 : OMA.S_oeis_a066065.concat 701 3 = 7013 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc709 : OMA.S_oeis_a066065.concat 709 13 = 70913 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq13]; rfl
private theorem cc719 : OMA.S_oeis_a066065.concat 719 3 = 7193 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc727 : OMA.S_oeis_a066065.concat 727 19 = 72719 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq19]; rfl
private theorem cc733 : OMA.S_oeis_a066065.concat 733 3 = 7333 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc739 : OMA.S_oeis_a066065.concat 739 3 = 7393 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc743 : OMA.S_oeis_a066065.concat 743 3 = 7433 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc751 : OMA.S_oeis_a066065.concat 751 7 = 7517 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc757 : OMA.S_oeis_a066065.concat 757 3 = 7573 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc761 : OMA.S_oeis_a066065.concat 761 23 = 76123 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq23]; rfl
private theorem cc769 : OMA.S_oeis_a066065.concat 769 13 = 76913 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq13]; rfl
private theorem cc773 : OMA.S_oeis_a066065.concat 773 17 = 77317 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq17]; rfl
private theorem cc787 : OMA.S_oeis_a066065.concat 787 3 = 7873 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc797 : OMA.S_oeis_a066065.concat 797 131 = 797131 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq131]; rfl
private theorem cc809 : OMA.S_oeis_a066065.concat 809 3 = 8093 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc811 : OMA.S_oeis_a066065.concat 811 7 = 8117 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc821 : OMA.S_oeis_a066065.concat 821 29 = 82129 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq29]; rfl
private theorem cc823 : OMA.S_oeis_a066065.concat 823 3 = 8233 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc827 : OMA.S_oeis_a066065.concat 827 3 = 8273 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc829 : OMA.S_oeis_a066065.concat 829 3 = 8293 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc839 : OMA.S_oeis_a066065.concat 839 11 = 83911 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc853 : OMA.S_oeis_a066065.concat 853 7 = 8537 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc857 : OMA.S_oeis_a066065.concat 857 3 = 8573 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc859 : OMA.S_oeis_a066065.concat 859 7 = 8597 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc863 : OMA.S_oeis_a066065.concat 863 11 = 86311 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc877 : OMA.S_oeis_a066065.concat 877 19 = 87719 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq19]; rfl
private theorem cc881 : OMA.S_oeis_a066065.concat 881 17 = 88117 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq17]; rfl
private theorem cc883 : OMA.S_oeis_a066065.concat 883 7 = 8837 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc887 : OMA.S_oeis_a066065.concat 887 29 = 88729 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq29]; rfl
private theorem cc907 : OMA.S_oeis_a066065.concat 907 31 = 90731 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq31]; rfl
private theorem cc911 : OMA.S_oeis_a066065.concat 911 29 = 91129 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq29]; rfl
private theorem cc919 : OMA.S_oeis_a066065.concat 919 43 = 91943 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq43]; rfl
private theorem cc929 : OMA.S_oeis_a066065.concat 929 3 = 9293 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc937 : OMA.S_oeis_a066065.concat 937 7 = 9377 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc941 : OMA.S_oeis_a066065.concat 941 3 = 9413 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc947 : OMA.S_oeis_a066065.concat 947 3 = 9473 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc953 : OMA.S_oeis_a066065.concat 953 3 = 9533 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc967 : OMA.S_oeis_a066065.concat 967 7 = 9677 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq7]; rfl
private theorem cc971 : OMA.S_oeis_a066065.concat 971 17 = 97117 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq17]; rfl
private theorem cc977 : OMA.S_oeis_a066065.concat 977 11 = 97711 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq11]; rfl
private theorem cc983 : OMA.S_oeis_a066065.concat 983 3 = 9833 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl
private theorem cc991 : OMA.S_oeis_a066065.concat 991 19 = 99119 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq19]; rfl
private theorem cc997 : OMA.S_oeis_a066065.concat 997 3 = 9973 := by
  unfold OMA.S_oeis_a066065.concat; rw [dq3]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a066065_R1.H1 := by
  intro p hp h5 h1000
  interval_cases p
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc5]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc7]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc11]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc13]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc17]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc19]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc23]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc29]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc31]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc37]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc41]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc43]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc47]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc53]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc59]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc61]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc67]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨29, by norm_num, by norm_num, by rw [cc71]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc73]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc79]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc83]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc89]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc97]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc101]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc103]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc107]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc109]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc113]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc127]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨47, by norm_num, by norm_num, by rw [cc131]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc137]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨13, by norm_num, by norm_num, by rw [cc139]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc149]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨31, by norm_num, by norm_num, by rw [cc151]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨31, by norm_num, by norm_num, by rw [cc157]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc163]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨29, by norm_num, by norm_num, by rw [cc167]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc173]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc179]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨19, by norm_num, by norm_num, by rw [cc181]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc191]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc193]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc197]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc199]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc211]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc223]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc227]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc229]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc233]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc239]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc241]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc251]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨17, by norm_num, by norm_num, by rw [cc257]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc263]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc269]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc271]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc277]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc281]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc283]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc293]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨13, by norm_num, by norm_num, by rw [cc307]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc311]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc313]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc317]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc331]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc337]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨29, by norm_num, by norm_num, by rw [cc347]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨13, by norm_num, by norm_num, by rw [cc349]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc353]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc359]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc367]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc373]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc379]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc383]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨17, by norm_num, by norm_num, by rw [cc389]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨19, by norm_num, by norm_num, by rw [cc397]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc401]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc409]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc419]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc421]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨17, by norm_num, by norm_num, by rw [cc431]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc433]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc439]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨71, by norm_num, by norm_num, by rw [cc443]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc449]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨37, by norm_num, by norm_num, by rw [cc457]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨41, by norm_num, by norm_num, by rw [cc461]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc463]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc467]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc479]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc487]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨17, by norm_num, by norm_num, by rw [cc491]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc499]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc503]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc509]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨47, by norm_num, by norm_num, by rw [cc521]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc523]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc541]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc547]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc557]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc563]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc569]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc571]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨13, by norm_num, by norm_num, by rw [cc577]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc587]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨41, by norm_num, by norm_num, by rw [cc593]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨29, by norm_num, by norm_num, by rw [cc599]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨61, by norm_num, by norm_num, by rw [cc601]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc607]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc613]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc617]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc619]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc631]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc641]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨19, by norm_num, by norm_num, by rw [cc643]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc647]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc653]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨29, by norm_num, by norm_num, by rw [cc659]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨37, by norm_num, by norm_num, by rw [cc661]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc673]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc677]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc683]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc691]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc701]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨13, by norm_num, by norm_num, by rw [cc709]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc719]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨19, by norm_num, by norm_num, by rw [cc727]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc733]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc739]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc743]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc751]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc757]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨23, by norm_num, by norm_num, by rw [cc761]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨13, by norm_num, by norm_num, by rw [cc769]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨17, by norm_num, by norm_num, by rw [cc773]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc787]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨131, by norm_num, by norm_num, by rw [cc797]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc809]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc811]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨29, by norm_num, by norm_num, by rw [cc821]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc823]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc827]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc829]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc839]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc853]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc857]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc859]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc863]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨19, by norm_num, by norm_num, by rw [cc877]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨17, by norm_num, by norm_num, by rw [cc881]; norm_num⟩
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc883]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨29, by norm_num, by norm_num, by rw [cc887]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨31, by norm_num, by norm_num, by rw [cc907]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨29, by norm_num, by norm_num, by rw [cc911]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨43, by norm_num, by norm_num, by rw [cc919]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc929]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc937]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc941]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc947]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc953]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨7, by norm_num, by norm_num, by rw [cc967]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨17, by norm_num, by norm_num, by rw [cc971]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨11, by norm_num, by norm_num, by rw [cc977]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc983]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨19, by norm_num, by norm_num, by rw [cc991]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · first | exact absurd hp (by decide) | exact ⟨3, by norm_num, by norm_num, by rw [cc997]; norm_num⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
