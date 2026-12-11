# Pre-encoding-hardening snapshots

The two text files preserve the exact code named by the earlier diagnostic and
inherited replay receipts. Their SHA-256 values are:

- guard_frontier_pre_hex.py.txt: 7bbc402538aa6db2376a29d1c412cacb598f5dd7ab9da6a3f1b387579e9ed3b6
- binary_source_pre_hex.py.txt: c3ac2147bb00a73ff411c25f1f227ab72fb39ae70b3aa1e7bc7e214f496ef653

These are provenance files, not imported production modules. The live modules
use the full signed-hexadecimal source encoding and pass the large-label
regression. The earlier raw m=3 diagnostic remains tied to its actual snapshot;
the final seventeen-suite replay is tied to the current implementation.
