import FSShared
import FSG0
import FSG1
import FSG2
import FSG3
import FSG4
import FSH0
import FSH1
import FSH2
import FSH3
import FSH4
import FSH5
import FSH6
import FSH7
import FSH8
import FSH9
import FSH10
import FSH11
import FSH12
import FSH13
import FSH14
import FSH15
import FSH16
import FSH17
import FSH18
import FSH19
namespace A344388.FineShared
theorem passG (k:ℕ)(hk:k<5085):nG k=true:=by
  by_cases h0:k<1200
  · exact bFSG0 k (by omega) (by omega)
  by_cases h1200:k<2400
  · exact bFSG1 k (by omega) (by omega)
  by_cases h2400:k<3600
  · exact bFSG2 k (by omega) (by omega)
  by_cases h3600:k<4800
  · exact bFSG3 k (by omega) (by omega)
  exact bFSG4 k (by omega) (by omega)
#print axioms passG
theorem passH (k:ℕ)(hk:k<5981):nH k=true:=by
  by_cases h0:k<300
  · exact bFSH0 k (by omega) (by omega)
  by_cases h300:k<600
  · exact bFSH1 k (by omega) (by omega)
  by_cases h600:k<900
  · exact bFSH2 k (by omega) (by omega)
  by_cases h900:k<1200
  · exact bFSH3 k (by omega) (by omega)
  by_cases h1200:k<1500
  · exact bFSH4 k (by omega) (by omega)
  by_cases h1500:k<1800
  · exact bFSH5 k (by omega) (by omega)
  by_cases h1800:k<2100
  · exact bFSH6 k (by omega) (by omega)
  by_cases h2100:k<2400
  · exact bFSH7 k (by omega) (by omega)
  by_cases h2400:k<2700
  · exact bFSH8 k (by omega) (by omega)
  by_cases h2700:k<3000
  · exact bFSH9 k (by omega) (by omega)
  by_cases h3000:k<3300
  · exact bFSH10 k (by omega) (by omega)
  by_cases h3300:k<3600
  · exact bFSH11 k (by omega) (by omega)
  by_cases h3600:k<3900
  · exact bFSH12 k (by omega) (by omega)
  by_cases h3900:k<4200
  · exact bFSH13 k (by omega) (by omega)
  by_cases h4200:k<4500
  · exact bFSH14 k (by omega) (by omega)
  by_cases h4500:k<4800
  · exact bFSH15 k (by omega) (by omega)
  by_cases h4800:k<5100
  · exact bFSH16 k (by omega) (by omega)
  by_cases h5100:k<5400
  · exact bFSH17 k (by omega) (by omega)
  by_cases h5400:k<5700
  · exact bFSH18 k (by omega) (by omega)
  exact bFSH19 k (by omega) (by omega)
#print axioms passH
end A344388.FineShared
