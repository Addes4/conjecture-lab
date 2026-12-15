# Post-hoc design experiment

Question after seeing `interference.json`: if a meter can safely sum a small
number of signed projections as well as its usual five energies, which scales
should get those projections? Use the two-bank replication data, only
all-inference panels. Calibrate expected noise using one- and two-source
packets of the other bank of the same subject. Evaluate at N=4 and N=8, for
5, 25 and 100 extra projection values per 200 ms packet. Optimize the sum
of expected squared reconstruction error normalized by squared mean
shortcut reading per channel; all five channels and all ten banks are
weighted equally. Compare shortcut only, uniform projections only,
uniform projections with shrinkage, adaptive allocation with shrinkage
and an oracle using the test moments. The oracle is a lower bound in this
estimator class, not deployable. Evaluate the Gaussian sketch risk analytically
conditional on the actual panel energies. This is a design calculation,
not hardware benchmarking. Raw signals and individual sketch coefficients
are not an inspector-facing deliverable.
