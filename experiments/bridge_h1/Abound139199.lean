import Row6Main
import Row6Cert1392
import Row6Cert1992
import Row6Cert2712

namespace Row6

theorem abound_139_2 : P2.ABound 139 2 40 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c139e2 cert_c139e2_ok

theorem abound_199_2 : P2.ABound 199 2 40 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c199e2 cert_c199e2_ok

theorem abound_271_2 : P2.ABound 271 2 40 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c271e2 cert_c271e2_ok

#print axioms abound_139_2
#print axioms abound_199_2
#print axioms abound_271_2

end Row6
