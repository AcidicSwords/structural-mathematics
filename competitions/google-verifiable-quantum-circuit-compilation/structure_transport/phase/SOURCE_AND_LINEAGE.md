# Source and lineage

The baseline inverse-square-root circuit and the sixteen chemistry members were
retrieved through the normal unauthenticated public Kaggle dataset API. All
downloads returned HTTP 200 and had the byte lengths listed by the public file
metadata. No login, account switching or access-control workaround was used.

* Dataset: <https://www.kaggle.com/datasets/ozertuu/quantum-sim-linalg-cache>
* Metadata: <https://www.kaggle.com/api/v1/datasets/view/ozertuu/quantum-sim-linalg-cache>
* Files: <https://www.kaggle.com/api/v1/datasets/list/ozertuu/quantum-sim-linalg-cache>
* Inverse square root: <https://www.kaggle.com/api/v1/datasets/download/ozertuu/quantum-sim-linalg-cache/invsqrt.kmb>
* Metadata version: 79, updated 2026-12-02T04:45:36.447Z.

The complete baseline digest is
`4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09`.
The cache metadata correctly describes it as 36 qubits. The supplied Apex
notebook's 37-qubit description is stale. No circuit generator or inverse-square-
root verifier run is embedded in that notebook; it copies the public artifact.

The cache is labeled CC0, but the supplied component lineage identifies
upstream Apache-2.0 work. The Apache license and original upstream NOTICE are
therefore preserved with the reference input and must accompany redistribution
of the derived circuit. The cache label is not treated as erasing upstream
notice obligations.

**Syed Asad Ali** is credited first as the original generator builder, following
the supplied full NOTICE. The notebook-provided later lineage credits Team
ThemBones / Danish Ali for family C; Rithvik Redrouthu / Shut up and Calculate
for the 37-qubit layout; maoxin123 for the subsequent 36-qubit circuit; and
evgendvorkin and varianceofx for later phase/divider improvements. The public
cache is maintained by ozertuu / Ertuğrul Özer. These attribution statements
follow the supplied notebooks; the exact generator ancestry of every binary
edit was not independently reconstructed.

Our derived artifact only removes instructions with identically false classical
guards and empty condition scopes. It introduces no new approximation,
measurement repair identity or resource-saving arithmetic design. Its source
hash, accepted output hash, removed source positions and complete-domain
functional certificate are all included in the cleanup receipt.

The requested Elias notebook URL returned 404 and its ordinary public kernel-
pull request returned 403 (`kernels.get` denied). Its code was not obtained and
is not the source of any implementation here. Retrieval receipts retain those
facts without suggesting that the notebook title identifies a particular
algorithm.

The primary-source context retained during research includes the public
`manwithacat/vqcc-tools` phase/measure-first implementation, the design-pattern
write-up at <https://almond.org/writing/quantum-circuit-design-patterns-1>, and
the shared repository's pinned exp-108 receipt at
<https://github.com/Acceleratorer/quantum-circuit-compilation-clean/tree/884620713e9a074503f90b4435500b4d941f7817/experiments/exp-108>.
These are prior-art and provenance references, not evidence that a new
leaderboard improvement was found.
