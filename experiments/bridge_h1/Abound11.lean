import Row6Main
import Row6CompactCut0012

namespace Row6

theorem abound_11_2 : P2.ABound 11 2 35 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num)
    Row6GeneratedCut.cut_12 Row6GeneratedCut.full_run_ok

#print axioms abound_11_2

end Row6
